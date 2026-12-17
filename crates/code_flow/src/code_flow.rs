mod analysis;
mod calls;
mod control;
mod data;
mod dependency;
mod index;
mod motion;
mod navigation;
mod view;
mod workspace_map;

use analysis::{Graph, Source};
use collections::{HashMap, HashSet};
use db::kvp::KeyValueStore;
use editor::{Editor, EditorEvent};
use gpui::{
    Action, AsyncWindowContext, Entity, EventEmitter, FocusHandle, Focusable, Subscription, Task,
    WeakEntity, actions,
};
use language::{Buffer, ToOffset};
use project::Project;
use serde::{Deserialize, Serialize};
use std::{ops::Range, path::PathBuf, sync::Arc, time::Duration};
use ui::prelude::*;
use util::ResultExt;
use workspace::{
    Workspace,
    dock::{DockPosition, Panel, PanelEvent},
};

actions!(
    code_flow,
    [
        /// Opens or closes the CodeFlow graph for the active editor.
        Toggle
    ]
);

#[derive(Clone, Copy, Default, Serialize, Deserialize, PartialEq, Eq, Hash)]
enum Mode {
    Workspace,
    #[serde(alias = "Functions")]
    File,
    #[default]
    #[serde(alias = "Control", alias = "Calls")]
    Flow,
    Data,
    Dependencies,
}

impl Mode {
    fn available(self) -> Self {
        match self {
            Self::Workspace | Self::File => Self::Flow,
            other => other,
        }
    }

    fn restore<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Self::deserialize(deserializer).map(Self::available)
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(default)]
struct Preferences {
    dock: String,
    #[serde(deserialize_with = "Mode::restore")]
    mode: Mode,
    follow: bool,
    active: bool,
    depth: usize,
    external: bool,
    standard: bool,
    horizontal: bool,
    minimap: bool,
    pin_view: bool,
    show_anonymous: bool,
    collapse_bodies: bool,
}

impl Preferences {
    fn show_library(&self, name: &str) -> bool {
        if name == "std" || name.starts_with("std::") || name == "std.compat" {
            self.standard
        } else {
            self.external
        }
    }
}

impl Default for Preferences {
    fn default() -> Self {
        Self {
            dock: "right".into(),
            mode: Mode::default(),
            follow: true,
            active: false,
            depth: 1,
            external: false,
            standard: false,
            horizontal: false,
            minimap: true,
            pin_view: true,
            show_anonymous: false,
            collapse_bodies: false,
        }
    }
}

#[derive(Clone, Default)]
struct CursorExpansion {
    function: Option<String>,
    section: Option<String>,
}

pub struct CodeFlow {
    workspace: WeakEntity<Workspace>,
    project: Entity<Project>,
    focus: FocusHandle,
    query: Entity<Editor>,
    query_text: String,
    show_filters: bool,
    hover: Option<usize>,
    pinned: HashSet<String>,
    map: workspace_map::WorkspaceMap,
    key: Option<String>,
    preferences: Preferences,
    _subscriptions: Vec<Subscription>,
    editor_subscription: Option<Subscription>,
    pending: Option<Task<()>>,
    source: Option<Arc<Source>>,
    buffer: Option<Entity<Buffer>>,
    path: PathBuf,
    selection: Range<usize>,
    selection_reversed: bool,
    reveal_cursor: bool,
    cursor_expansion: CursorExpansion,
    snapshot: Option<language::BufferSnapshot>,
    incomplete: bool,
    highlighted: Option<WeakEntity<Editor>>,
    back: Vec<navigation::Visit>,
    forward: Vec<navigation::Visit>,
    navigating: Option<Task<()>>,
    current: Option<usize>,
    graph: Arc<Graph>,
    graph_mode: Mode,
    syntax: view::Styles,
    styling: Option<Task<()>>,
    selected: HashSet<String>,
    viewport: view::Viewport,
    index_remaining: usize,
    index_progress: motion::IndexProgress,
    mode_indicator: motion::Indicator,
    tab_views: HashMap<Mode, navigation::TabView>,
    index: Arc<parking_lot::Mutex<index::ProjectIndex>>,
    indexing: Option<Task<()>>,
    rendering: Option<Task<()>>,
    resolving: Option<Task<()>>,
    semantic: Arc<calls::Semantic>,
    flow_root: Option<String>,
    all_functions: bool,
    expanded: HashSet<String>,
}

impl CodeFlow {
    pub async fn load(
        workspace: WeakEntity<Workspace>,
        mut cx: AsyncWindowContext,
    ) -> anyhow::Result<Entity<Self>> {
        let key = workspace.read_with(&cx, |workspace, cx| {
            let mut roots = workspace.root_paths(cx);
            if !roots.is_empty() {
                roots.sort();
                let project = workspace.project().read(cx);
                if project.is_local() {
                    return Some(format!("CodeFlow-roots-{roots:?}"));
                }
                if let Some(connection) = project.remote_connection_options(cx) {
                    return Some(format!(
                        "CodeFlow-remote-{}-{roots:?}",
                        connection.host_key()
                    ));
                }
            }
            workspace
                .database_id()
                .map(|id| i64::from(id).to_string())
                .or(workspace.session_id())
                .map(|id| format!("CodeFlow-{id}"))
        })?;
        let mut preferences = Preferences::default();
        if let Some(key) = key.clone() {
            let store = cx.update(|_, cx| KeyValueStore::global(cx))?;
            if let Some(json) = cx
                .background_spawn(async move { store.read_kvp(&key) })
                .await
                .log_err()
                .flatten()
            {
                preferences = serde_json::from_str(&json).log_err().unwrap_or_default();
            }
        }
        let handle = workspace
            .upgrade()
            .ok_or_else(|| anyhow::anyhow!("Workspace closed"))?;
        let project = handle.read_with(&cx, |workspace, _| workspace.project().clone());
        cx.update(|window, cx| {
            cx.new(|cx| {
                let query = cx.new(|cx| {
                    let mut editor = Editor::single_line(window, cx);
                    editor.set_placeholder_text("Search · file:fit.cpp · ns:fit", window, cx);
                    editor
                });
                let search = cx.subscribe(&query, |this: &mut Self, query, event, cx| {
                    if let EditorEvent::BufferEdited = event {
                        let text = query.read(cx).text(cx).to_lowercase();
                        if this.query_text != text {
                            this.query_text = text;
                            this.rebuild(cx);
                        }
                    }
                });
                let subscription = cx.subscribe(&handle, |this: &mut Self, _, event, cx| {
                    if matches!(event, workspace::Event::ActiveItemChanged)
                        && this.preferences.active
                    {
                        this.attach(cx);
                    }
                });
                let project_events = cx.subscribe(&project, |this: &mut Self, _, event, cx| {
                    if !this.preferences.active {
                        return;
                    }
                    match event {
                        project::Event::WorktreeUpdatedEntries(_, changes)
                            if this.preferences.mode == Mode::Workspace
                                || changes.iter().any(|(path, _, _)| {
                                    index::supported(std::path::Path::new(path.as_unix_str()))
                                }) =>
                        {
                            this.index_project(cx)
                        }
                        project::Event::WorktreeAdded(_)
                        | project::Event::WorktreeRemoved(_)
                        | project::Event::EntryRenamed { .. } => this.index_project(cx),
                        project::Event::LanguageServerBufferRegistered { .. } => {
                            this.resolve_calls(cx)
                        }
                        _ => {}
                    }
                });
                Self {
                    workspace,
                    project,
                    focus: cx.focus_handle(),
                    query,
                    query_text: String::new(),
                    show_filters: false,
                    hover: None,
                    pinned: HashSet::default(),
                    map: workspace_map::WorkspaceMap::default(),
                    key,
                    preferences,
                    _subscriptions: vec![subscription, project_events, search],
                    editor_subscription: None,
                    pending: None,
                    source: None,
                    buffer: None,
                    path: PathBuf::new(),
                    selection: 0..0,
                    selection_reversed: false,
                    reveal_cursor: false,
                    cursor_expansion: CursorExpansion::default(),
                    snapshot: None,
                    incomplete: false,
                    highlighted: None,
                    back: Vec::new(),
                    forward: Vec::new(),
                    navigating: None,
                    current: None,
                    graph: Arc::default(),
                    graph_mode: Mode::default(),
                    syntax: Default::default(),
                    styling: None,
                    selected: HashSet::default(),
                    viewport: view::Viewport::new(),
                    index_remaining: 0,
                    index_progress: Default::default(),
                    mode_indicator: Default::default(),
                    tab_views: HashMap::default(),
                    index: Arc::default(),
                    indexing: None,
                    rendering: None,
                    resolving: None,
                    semantic: Arc::default(),
                    flow_root: None,
                    all_functions: true,
                    expanded: HashSet::default(),
                }
            })
        })
    }

    pub fn is_active(&self) -> bool {
        self.preferences.active
    }

    fn show_all_functions(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.remember(cx);
        self.reset_cursor_tracking();
        self.all_functions = true;
        self.viewport.expand_lambda_groups();
        self.flow_root = None;
        self.expanded.clear();
        self.viewport.reset();
        self.restore_search(String::new(), false, window, cx);
        self.render_project(cx);
        cx.notify();
    }

    fn open_function(
        &mut self,
        key: String,
        site: analysis::Site,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.remember(cx);
        self.select_tab(Mode::Flow, window, cx);
        self.reset_cursor_tracking();
        self.all_functions = false;
        self.viewport.open_function(&key);
        self.flow_root = Some(key.clone());
        self.expanded.clear();
        self.expanded.insert(key);
        self.restore_search(String::new(), false, window, cx);
        self.index_project(cx);
        self.save(cx);
        self.jump(site, false, window, cx);
        cx.notify();
    }

    fn save(&self, cx: &mut Context<Self>) {
        let Some(key) = self.key.clone() else { return };
        let Some(json) = serde_json::to_string(&self.preferences).log_err() else {
            return;
        };
        let store = KeyValueStore::global(cx);
        cx.background_spawn(async move {
            store.write_kvp(key, json).await.log_err();
        })
        .detach();
    }

    fn attach(&mut self, cx: &mut Context<Self>) {
        self.clear_highlight(cx);
        self.editor_subscription = None;
        if self.preferences.mode == Mode::Workspace {
            self.pending = None;
            self.rendering = None;
            self.resolving = None;
            self.styling = None;
            self.index_project(cx);
            return;
        }
        let Some(editor) = self
            .workspace
            .upgrade()
            .and_then(|workspace| workspace.read(cx).active_item_as::<Editor>(cx))
        else {
            self.pending = None;
            self.source = None;
            self.rendering = None;
            self.resolving = None;
            self.buffer = None;
            self.path.clear();
            self.current = None;
            self.selection = 0..0;
            self.selection_reversed = false;
            self.snapshot = None;
            self.graph = Arc::default();
            self.incomplete = false;
            self.index_project(cx);
            cx.notify();
            return;
        };
        self.editor_subscription = Some(cx.subscribe(
            &editor,
            |this, editor, event, cx| match event {
                EditorEvent::SelectionsChanged { local: true } if this.preferences.follow => {
                    this.sync(editor, false, cx)
                }
                EditorEvent::BufferEdited | EditorEvent::Reparsed(_) => this.sync(editor, true, cx),
                _ => {}
            },
        ));
        self.sync(editor, true, cx);
        self.index_project(cx);
    }

    fn sync(&mut self, editor: Entity<Editor>, changed: bool, cx: &mut Context<Self>) {
        let editor = editor.read(cx);
        let multi = editor.buffer().read(cx);
        let snapshot = multi.snapshot(cx);
        let selection = editor.selections.newest_anchor();
        let Some((anchor, buffer_snapshot)) = snapshot.anchor_to_buffer_anchor(selection.head())
        else {
            return;
        };
        let Some(buffer) = multi.buffer(anchor.buffer_id) else {
            return;
        };
        let head = anchor.to_offset(buffer_snapshot);
        let tail = snapshot
            .anchor_to_buffer_anchor(selection.tail())
            .filter(|(tail, _)| tail.buffer_id == anchor.buffer_id)
            .map(|(tail, buffer)| tail.to_offset(buffer))
            .unwrap_or(head);
        let path = buffer_snapshot
            .file()
            .and_then(|file| file.file_system_abs_path(cx))
            .unwrap_or_else(|| PathBuf::from(format!("Untitled-{:?}", anchor.buffer_id)));
        let switched = self.buffer.as_ref() != Some(&buffer) || self.path != path;
        let range = head.min(tail)..head.max(tail);
        let reversed = head < tail;
        if !changed
            && !switched
            && self.source.is_some()
            && (self.selection != range || self.selection_reversed != reversed)
            && self.navigating.as_ref().is_none_or(Task::is_ready)
        {
            self.reveal_cursor = true;
        }
        if switched || self.preferences.follow {
            self.selection = range;
            self.selection_reversed = reversed;
        }
        if !changed && !switched {
            self.clear_highlight(cx);
            // A selection can arrive before the new buffer's first parse. Its
            // missing root must not overwrite the visit we're restoring.
            if self.source.is_none() {
                return;
            }
            if self.current != self.current_index() {
                self.rebuild(cx);
            } else if self.reveal_cursor && self.follow_line() {
                self.render_project(cx);
            } else if self.rendering.as_ref().is_none_or(Task::is_ready) {
                self.select_current(cx);
            }
            return;
        }
        self.pending = None;
        self.rendering = None;
        self.resolving = None;
        if switched {
            // A graph jump already selected its destination and may be restoring history.
            if self.path != path && self.navigating.as_ref().is_none_or(Task::is_ready) {
                self.reset_cursor_tracking();
                self.all_functions = true;
                self.flow_root = None;
                self.expanded.clear();
            }
            self.viewport.expand_lambda_groups();
            self.path = path;
            self.snapshot = None;
            self.incomplete = false;
            self.buffer = Some(buffer.clone());
            if self.preferences.mode != Mode::Workspace {
                self.viewport.changed_function();
            }
            self.source = None;
            cx.notify();
        }
        if matches!(
            *buffer.read(cx).parse_status().borrow(),
            language::ParseStatus::Parsing
        ) {
            return;
        }
        let snapshot = buffer_snapshot.clone();
        let previous = self.snapshot.clone();
        let old_source = self.source.clone();
        self.pending = Some(cx.spawn(async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(75))
                .await;
            let next = snapshot.clone();
            let source = cx
                .background_spawn(async move {
                    let changed: Vec<_> = previous
                        .as_ref()
                        .into_iter()
                        .flat_map(|old| {
                            snapshot
                                .edits_since::<usize>(old.version())
                                .map(|edit| edit.new)
                        })
                        .collect();
                    let tree = snapshot
                        .syntax_layers()
                        .find(|layer| layer.node().kind() == "translation_unit")?;
                    Some(Arc::new(Source::update(
                        tree.node(),
                        snapshot.text().into(),
                        old_source.as_deref(),
                        &changed,
                    )))
                })
                .await;
            this.update(cx, |this, cx| {
                this.incomplete = source.as_ref().is_some_and(|source| source.incomplete);
                if this.incomplete
                    && this.source.is_some()
                    && source
                        .as_ref()
                        .and_then(|source| {
                            source
                                .at(source
                                    .selection_offset(&this.selection, this.selection_reversed))
                        })
                        .is_none_or(|function| function.incomplete)
                {
                    cx.notify();
                    return;
                }
                if this.preferences.follow
                    && this.navigating.as_ref().is_none_or(Task::is_ready)
                    && (this.cursor_expansion.function.is_some()
                        || this.cursor_expansion.section.is_some())
                    && this
                        .snapshot
                        .as_ref()
                        .is_some_and(|old| old.version() != next.version())
                {
                    this.reveal_cursor = true;
                }
                this.snapshot = Some(next);
                this.source = source;
                this.rebuild(cx);
            })
            .log_err();
        }));
    }

    fn cursor_offset(&self) -> usize {
        self.source.as_ref().map_or(self.selection.start, |source| {
            source.selection_offset(&self.selection, self.selection_reversed)
        })
    }

    fn reset_cursor_tracking(&mut self) {
        self.cursor_expansion = CursorExpansion::default();
        self.reveal_cursor = false;
    }

    fn follow_line(&mut self) -> bool {
        if self.preferences.mode != Mode::Flow || !self.preferences.follow {
            return false;
        }
        let offset = self.cursor_offset();
        let current = self.source.as_ref().and_then(|source| source.at(offset));
        let function = current.map(|function| analysis::Vertex::function_key(&self.path, function));
        let section = current.zip(function.as_ref()).and_then(|(current, key)| {
            current
                .body
                .section_at(key, offset.checked_sub(current.span.start)?)
        });
        let mut changed = false;
        // Only close nodes that were opened by following the cursor. The user's
        // explicit expansions belong to the view, even when the cursor leaves.
        if self.cursor_expansion.section != section
            && let Some(previous) = self.cursor_expansion.section.take()
        {
            changed |= self.expanded.remove(&previous);
        }
        if let Some(section) = section
            && self.expanded.insert(section.clone())
        {
            self.cursor_expansion.section = Some(section);
            changed = true;
        }
        if self.cursor_expansion.function != function
            && let Some(previous) = self.cursor_expansion.function.take()
            && self.expanded.remove(&previous)
        {
            self.viewport.follow_function(previous, false);
            changed = true;
        }
        if let Some(key) = function
            && self.expanded.insert(key.clone())
        {
            self.viewport.follow_function(key.clone(), true);
            self.cursor_expansion.function = Some(key);
            changed = true;
        }
        changed
    }

    fn current_index(&self) -> Option<usize> {
        self.source
            .as_ref()?
            .at(self.cursor_offset())
            .map(|function| function.span.start)
    }

    fn rebuild(&mut self, cx: &mut Context<Self>) {
        if self.preferences.mode == Mode::Workspace {
            self.refresh_map(cx);
            return;
        }
        let current = self.current_index();
        if self.current != current && !(self.preferences.mode == Mode::Flow && self.all_functions) {
            self.viewport.changed_function();
        }
        self.current = current;
        self.resolving = None;
        self.rendering = None;
        self.semantic = Arc::default();
        if self.preferences.mode == Mode::Flow && !self.all_functions {
            if current.is_none() && self.source.is_some() {
                self.all_functions = true;
                self.viewport.expand_lambda_groups();
            }
            let root = self
                .source
                .as_ref()
                .and_then(|source| source.at(self.cursor_offset()))
                .map(|function| analysis::Vertex::function_key(&self.path, function));
            if self.flow_root != root {
                self.cursor_expansion = CursorExpansion::default();
                self.expanded.clear();
                if !self.preferences.collapse_bodies {
                    self.expanded.extend(root.iter().cloned());
                }
                self.flow_root = root;
            }
        }
        if self.source.is_none() {
            self.install(Graph::default(), cx);
            return;
        }
        if self.reveal_cursor {
            self.follow_line();
        }
        self.render_project(cx);
        self.resolve_calls(cx);
    }

    fn install(&mut self, mut graph: Graph, cx: &mut Context<Self>) {
        if self.preferences.mode != Mode::Workspace && !self.query_text.is_empty() {
            graph.filter(&self.query_text);
        }
        self.hover = None;
        if self.preferences.pin_view {
            self.viewport.clear_dragged_nodes(&self.pinned);
        }
        self.viewport
            .layout(&self.graph, &graph, &self.preferences, cx);
        self.graph_mode = self.preferences.mode;
        self.graph = Arc::new(graph);
        if self.graph_mode == Mode::Workspace {
            self.selected
                .retain(|key| self.graph.vertices.iter().any(|node| &node.key == key));
            cx.notify();
        } else {
            self.style_graph(cx);
            self.select_current(cx);
        }
    }

    fn select_current(&mut self, cx: &mut Context<Self>) {
        self.selected.clear();
        let offset = self.cursor_offset();
        let current = self.source.as_ref().and_then(|source| source.at(offset));
        let mut target = None;
        for vertex in &self.graph.vertices {
            let span = &vertex.site.span;
            if vertex.site.path != self.path {
                continue;
            }
            let function = vertex.kind == analysis::Kind::Function;
            let at_cursor = span.contains(&offset)
                || (function && current.is_some_and(|current| current.name_range == *span));
            if at_cursor
                || (!self.selection.is_empty()
                    && span.start < self.selection.end
                    && span.end > self.selection.start)
            {
                self.selected.insert(vertex.key.clone());
            }
            if at_cursor
                && target.is_none_or(|previous: &analysis::Vertex| {
                    (function, span.len())
                        < (
                            previous.kind == analysis::Kind::Function,
                            previous.site.span.len(),
                        )
                })
            {
                target = Some(vertex);
            }
        }
        if std::mem::take(&mut self.reveal_cursor)
            && let Some(target) = target
        {
            self.viewport
                .follow_node(&target.key, self.preferences.pin_view, cx);
        }
        if self.graph_mode == Mode::Dependencies
            && self.selected.is_empty()
            && let Some(file) = self
                .graph
                .root
                .and_then(|root| self.graph.vertices.get(root))
        {
            self.selected.insert(file.key.clone());
        }
        cx.notify();
    }
}

impl Focusable for CodeFlow {
    fn focus_handle(&self, _: &App) -> FocusHandle {
        self.focus.clone()
    }
}
impl EventEmitter<PanelEvent> for CodeFlow {}
impl Panel for CodeFlow {
    fn persistent_name() -> &'static str {
        "CodeFlow"
    }
    fn panel_key() -> &'static str {
        "CodeFlow"
    }
    fn position(&self, _: &Window, _: &App) -> DockPosition {
        match self.preferences.dock.as_str() {
            "left" => DockPosition::Left,
            "bottom" => DockPosition::Bottom,
            _ => DockPosition::Right,
        }
    }
    fn position_is_valid(&self, _: DockPosition) -> bool {
        true
    }
    fn set_position(&mut self, position: DockPosition, _: &mut Window, cx: &mut Context<Self>) {
        let dock = match position {
            DockPosition::Left => "left",
            DockPosition::Right => "right",
            DockPosition::Bottom => "bottom",
        };
        if self.preferences.dock == dock {
            return;
        }
        self.preferences.dock = dock.into();
        self.save(cx);
        // Dock observes SettingsStore to move panels. This position is workspace-local.
        cx.update_global::<settings::SettingsStore, _>(|_, _| {});
        cx.notify();
    }
    fn default_size(&self, _: &Window, _: &App) -> Pixels {
        px(440.)
    }
    fn icon(&self, _: &Window, _: &App) -> Option<IconName> {
        Some(IconName::GitGraph)
    }
    fn icon_tooltip(&self, _: &Window, _: &App) -> Option<&'static str> {
        Some("CodeFlow")
    }
    fn toggle_action(&self) -> Box<dyn Action> {
        Box::new(Toggle)
    }
    fn starts_open(&self, _: &Window, _: &App) -> bool {
        self.preferences.active
    }
    fn activation_priority(&self) -> u32 {
        0
    }
    fn set_active(&mut self, active: bool, _: &mut Window, cx: &mut Context<Self>) {
        self.preferences.active = active;
        self.save(cx);
        if active {
            let panel = cx.weak_entity();
            cx.defer(move |cx| {
                panel
                    .update(cx, |this, cx| {
                        if this.preferences.active {
                            this.attach(cx);
                        }
                    })
                    .log_err();
            });
        } else {
            self.clear_highlight(cx);
            self.editor_subscription = None;
            self.indexing = None;
            self.rendering = None;
            self.resolving = None;
            self.styling = None;
            self.pending = None;
        }
    }
}

#[cfg(test)]
mod tests;
