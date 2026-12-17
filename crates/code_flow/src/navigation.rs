use super::*;
use analysis::Site;
use editor::{RowHighlightOptions, SelectionEffects, scroll::Autoscroll};
use language::Bias;

pub(super) struct TabView {
    viewport: view::ViewState,
    pinned: HashSet<String>,
    query: String,
    show_filters: bool,
}

pub(super) struct Visit {
    site: Site,
    selection_reversed: bool,
    mode: Mode,
    view: TabView,
    flow_root: Option<String>,
    all_functions: bool,
    expanded: HashSet<String>,
    cursor_expansion: CursorExpansion,
    folders: workspace_map::Expansion,
}

impl CodeFlow {
    fn visit(&self, cx: &App) -> Visit {
        Visit {
            site: Site {
                path: self.path.clone(),
                span: self.selection.clone(),
            },
            selection_reversed: self.selection_reversed,
            mode: self.preferences.mode,
            view: self.tab_view(cx),
            flow_root: self.flow_root.clone(),
            all_functions: self.all_functions,
            expanded: self.expanded.clone(),
            cursor_expansion: self.cursor_expansion.clone(),
            folders: self.map.expansion.clone(),
        }
    }

    pub(super) fn remember(&mut self, cx: &App) {
        self.back.push(self.visit(cx));
        self.forward.clear();
    }

    fn tab_view(&self, cx: &App) -> TabView {
        TabView {
            viewport: self.viewport.state(),
            pinned: self.pinned.clone(),
            query: self.query.read(cx).text(cx),
            show_filters: self.show_filters,
        }
    }

    pub(super) fn remember_tab(&mut self, cx: &App) {
        self.tab_views
            .insert(self.preferences.mode, self.tab_view(cx));
    }

    pub(super) fn restore_search(
        &mut self,
        query: String,
        open: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.show_filters = open || !query.is_empty();
        if self.query.read(cx).text(cx) != query {
            self.query_text = query.to_lowercase();
            self.query
                .update(cx, |editor, cx| editor.set_text(query, window, cx));
        }
    }

    fn restore_tab(&mut self, view: Option<TabView>, window: &mut Window, cx: &mut Context<Self>) {
        if let Some(view) = view {
            self.viewport.restore(Some(view.viewport));
            self.pinned = view.pinned;
            self.restore_search(view.query, view.show_filters, window, cx);
        } else {
            self.viewport.restore(None);
            self.pinned.clear();
            self.restore_search(String::new(), false, window, cx);
        }
    }

    pub(super) fn select_tab(&mut self, mode: Mode, window: &mut Window, cx: &mut Context<Self>) {
        self.remember_tab(cx);
        self.preferences.mode = mode;
        let view = self.tab_views.remove(&mode);
        self.restore_tab(view, window, cx);
    }

    pub(super) fn switch_tab(&mut self, mode: Mode, window: &mut Window, cx: &mut Context<Self>) {
        let mode = mode.available();
        if self.preferences.mode == mode {
            return;
        }
        let switch_folders = mode == Mode::Workspace || self.preferences.mode == Mode::Workspace;
        self.select_tab(mode, window, cx);
        if switch_folders {
            self.graph = Arc::default();
            self.graph_mode = mode;
            self.selected.clear();
            self.hover = None;
            self.attach(cx);
        } else {
            self.rebuild(cx);
        }
        self.save(cx);
        cx.notify();
    }

    pub(super) fn clear_highlight(&mut self, cx: &mut Context<Self>) {
        if let Some(editor) = self.highlighted.take().and_then(|editor| editor.upgrade()) {
            editor.update(cx, |editor, cx| {
                editor.clear_row_highlights::<Self>();
                cx.notify();
            });
        }
    }

    pub(super) fn mark(&mut self, site: &Site, cx: &mut Context<Self>) {
        self.clear_highlight(cx);
        if self.path != site.path {
            return;
        }
        let Some(buffer) = &self.buffer else { return };
        let Some(editor) = self
            .workspace
            .upgrade()
            .and_then(|workspace| workspace.read(cx).active_item_as::<Editor>(cx))
        else {
            return;
        };
        let source = buffer.read(cx);
        if site.span.end > source.len() {
            return;
        }
        let start = source.clip_offset(site.span.start, Bias::Left);
        let end = source.clip_offset(site.span.end, Bias::Right);
        let range = source.anchor_before(start)..source.anchor_after(end);
        editor.update(cx, |editor, cx| {
            let snapshot = editor.buffer().read(cx).snapshot(cx);
            if let Some(range) = snapshot.anchor_range_in_buffer(range) {
                editor.highlight_rows::<Self>(
                    range,
                    |cx| cx.theme().colors().element_selected,
                    RowHighlightOptions {
                        autoscroll: true,
                        ..Default::default()
                    },
                    cx,
                );
                cx.notify();
            }
        });
        self.highlighted = Some(editor.downgrade());
    }

    pub(super) fn travel(&mut self, forward: bool, window: &mut Window, cx: &mut Context<Self>) {
        let destination = if forward {
            self.forward.pop()
        } else {
            self.back.pop()
        };
        if let Some(destination) = destination {
            let current = self.visit(cx);
            self.remember_tab(cx);
            if forward {
                self.back.push(current);
            } else {
                self.forward.push(current);
            }
            self.preferences.mode = destination.mode;
            self.restore_tab(Some(destination.view), window, cx);
            self.flow_root = destination.flow_root;
            self.all_functions = destination.all_functions;
            self.expanded = destination.expanded;
            self.cursor_expansion = destination.cursor_expansion;
            self.map.expansion = destination.folders;
            self.save(cx);
            self.index_project(cx);
            if destination.site.path.as_os_str().is_empty() {
                self.rebuild(cx);
            } else {
                self.navigate(
                    destination.site,
                    destination.selection_reversed,
                    false,
                    window,
                    cx,
                );
            }
            cx.notify();
        }
    }

    pub(super) fn jump(
        &mut self,
        site: Site,
        record: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.navigate(site, false, record, window, cx);
    }

    fn navigate(
        &mut self,
        site: Site,
        reversed: bool,
        record: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.reveal_cursor = false;
        self.clear_highlight(cx);
        let Some(workspace) = self.workspace.upgrade() else {
            return;
        };
        let task = if site.path == self.path {
            None
        } else {
            let Some(path) = self
                .project
                .read(cx)
                .project_path_for_absolute_path(&site.path, cx)
            else {
                return;
            };
            Some(workspace.update(cx, |workspace, cx| {
                workspace.open_path(path, None, true, window, cx)
            }))
        };
        if record {
            self.remember(cx);
        }
        self.navigating = Some(cx.spawn_in(window, async move |this, cx| {
            let editor = if let Some(task) = task {
                let Some(item) = task.await.log_err() else {
                    return;
                };
                cx.update(|_, cx| item.act_as::<Editor>(cx))
                    .log_err()
                    .flatten()
            } else {
                workspace.read_with(cx, |workspace, cx| workspace.active_item_as::<Editor>(cx))
            };
            let Some(editor) = editor else { return };
            editor
                .update_in(cx, |editor, window, cx| {
                    let Some(buffer) = editor.active_buffer(cx) else {
                        return;
                    };
                    let buffer = buffer.read(cx);
                    if site.span.end > buffer.len() {
                        return;
                    }
                    let start = buffer.clip_offset(site.span.start, Bias::Left);
                    let end = buffer.clip_offset(site.span.end, Bias::Right);
                    let range = buffer.anchor_before(start)..buffer.anchor_after(end);
                    let snapshot = editor.buffer().read(cx).snapshot(cx);
                    if let Some(range) = snapshot.anchor_range_in_buffer(range) {
                        let range = if reversed {
                            range.end..range.start
                        } else {
                            range
                        };
                        editor.change_selections(
                            SelectionEffects::scroll(Autoscroll::center()).unfold(),
                            window,
                            cx,
                            |selections| selections.select_ranges(Some(range)),
                        );
                        editor.focus_handle(cx).focus(window, cx);
                    }
                })
                .log_err();
            this.update(cx, |this, cx| {
                this.selection = site.span;
                this.selection_reversed = reversed;
                this.sync(editor, true, cx);
                cx.notify();
            })
            .log_err();
        }));
    }
}
