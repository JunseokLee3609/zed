use super::*;
use analysis::{Kind, Vertex};
use gpui::{
    Bounds, MouseButton, MouseDownEvent, MouseMoveEvent, MouseUpEvent, PinchEvent, Point,
    ScrollEvent, ScrollSource, canvas, point, size,
};
use gpui::{Hsla, PathBuilder};
use ui::{ContextMenu, PopoverMenu, Tooltip, right_click_menu};

const WIDTH: f32 = 190.;
const HEIGHT: f32 = 44.;
const ROW: f32 = 90.;
const MIN_FLOW_ROW: f32 = HEIGHT + 32.;
const BRANCH_GAP: f32 = 16.;
const FOLDER_GAP: f32 = 26.;
const WORKSPACE_ROW: f32 = 76.;

impl Vertex {
    fn is_return(&self) -> bool {
        self.kind == Kind::Return
    }

    fn is_symbol(&self) -> bool {
        matches!(
            self.kind,
            Kind::Function | Kind::External | Kind::Class | Kind::Namespace
        )
    }

    pub(crate) fn display_name(&self) -> &str {
        if !self.is_symbol() {
            return &self.title;
        }
        // A qualifier inside a template argument or conversion operator belongs to the name.
        let mut depth = 0usize;
        let mut start = 0;
        for (index, ch) in self.title.char_indices() {
            match ch {
                '<' => depth += 1,
                '>' => depth = depth.saturating_sub(1),
                ':' if depth == 0 && self.title[index..].starts_with("::") => {
                    start = index + 2;
                    if self.title[start..].starts_with("operator") {
                        break;
                    }
                }
                _ => {}
            }
        }
        &self.title[start..]
    }
}

pub(super) fn symbol_contexts(graph: &Graph) -> HashMap<usize, String> {
    let mut names = HashMap::<&str, Vec<usize>>::default();
    for (index, vertex) in graph.vertices.iter().enumerate() {
        if vertex.is_symbol() {
            names.entry(vertex.display_name()).or_default().push(index);
        }
    }
    let mut contexts = HashMap::default();
    for (name, indices) in names.into_iter().filter(|(_, indices)| indices.len() > 1) {
        let mut scopes = HashMap::default();
        let mut signatures = HashMap::default();
        let mut locations = HashMap::default();
        for &index in &indices {
            let vertex = &graph.vertices[index];
            *scopes.entry(&vertex.title).or_insert(0usize) += 1;
            let path = &vertex.site.path;
            for parent in path.ancestors().skip(1) {
                if let Ok(suffix) = path.strip_prefix(parent) {
                    *locations.entry(suffix).or_insert(0usize) += 1;
                }
            }
            *signatures
                .entry((&vertex.title, &vertex.detail))
                .or_insert(0usize) += 1;
        }
        for index in indices {
            let vertex = &graph.vertices[index];
            let scope = vertex
                .title
                .strip_suffix(name)
                .unwrap_or_default()
                .trim_end_matches("::");
            let mut parts = Vec::new();
            if scopes.len() > 1 && !scope.is_empty() {
                parts.push(scope.to_string());
            }
            let duplicate = signatures[&(&vertex.title, &vertex.detail)] > 1;
            if !duplicate && scopes[&vertex.title] > 1 && vertex.kind == Kind::Function {
                let parameters = vertex
                    .detail
                    .split_once(name)
                    .and_then(|(_, suffix)| suffix.find('(').map(|start| &suffix[start..]));
                if let Some(parameters) = parameters {
                    parts.push(parameters.to_owned());
                }
            }
            if parts.is_empty() || duplicate {
                let path = &vertex.site.path;
                let suffix = path
                    .ancestors()
                    .skip(1)
                    .filter_map(|parent| path.strip_prefix(parent).ok())
                    .find(|suffix| locations.get(suffix) == Some(&1))
                    .unwrap_or(path);
                let mut location = suffix.display().to_string();
                if let Some((line, _)) = graph.snippets.get(&vertex.key) {
                    location.push_str(&format!(":{line}"));
                }
                parts.push(location);
            }
            contexts.insert(index, parts.join("  "));
        }
    }
    contexts
}

fn split_label(name: &str, capacity: usize) -> (&str, Option<&str>) {
    let length = name.chars().count();
    if length <= capacity || length < 2 {
        return (name, None);
    }
    let expression = name.contains([' ', '(']);
    let mut previous = None;
    let split = name
        .char_indices()
        .enumerate()
        .filter_map(|(position, (byte, ch))| {
            let boundary = match previous {
                Some(' ' | ',' | '=') if expression => 0,
                Some('_' | '-' | '.' | '>') => 1,
                _ if expression && ch == '(' => 1,
                Some(before) if ch.is_uppercase() && !before.is_uppercase() => 1,
                _ => 2,
            };
            previous = Some(ch);
            if position == 0 {
                return None;
            }
            let overflow = position.max(length - position).saturating_sub(capacity);
            Some((
                (
                    overflow.saturating_sub(2),
                    boundary,
                    (2 * position).abs_diff(length),
                ),
                byte,
            ))
        })
        .min()
        .map(|(_, byte)| byte);
    if let Some(byte) = split {
        let (first, second) = name.split_at(byte);
        (first, Some(second))
    } else {
        (name, None)
    }
}

#[derive(Clone, PartialEq)]
enum ExpansionTarget {
    Function(String),
    Path(PathBuf),
}

impl ExpansionTarget {
    fn includes(&self, vertex: &Vertex) -> bool {
        match self {
            Self::Path(path) => vertex.site.path.starts_with(path),
            // Graph::expand scopes every block key by its enclosing definition's key.
            Self::Function(key) => {
                vertex.key == *key
                    || (!vertex.is_symbol()
                        && vertex
                            .key
                            .strip_prefix(key)
                            .is_some_and(|suffix| suffix.starts_with(':')))
            }
        }
    }
}

#[derive(Default)]
struct ExpansionFocus {
    history: Vec<(ExpansionTarget, motion::Camera)>,
    members: HashSet<String>,
    neighbors: HashSet<usize>,
}

impl ExpansionFocus {
    fn update(&mut self, graph: &Graph) {
        self.members.clear();
        self.neighbors.clear();
        let Some((target, _)) = self.history.last() else {
            return;
        };
        self.members.extend(
            graph
                .vertices
                .iter()
                .filter(|node| target.includes(node))
                .map(|node| node.key.clone()),
        );
        if self.members.is_empty() {
            self.history.clear();
            return;
        }
        for edge in &graph.edges {
            if self.members.contains(&graph.vertices[edge.from].key) {
                self.neighbors.insert(edge.to);
            }
            if self.members.contains(&graph.vertices[edge.to].key) {
                self.neighbors.insert(edge.from);
            }
        }
    }

    fn opacity(&self, index: usize, key: &str) -> f32 {
        if self.members.is_empty() || self.members.contains(key) {
            1.
        } else if self.neighbors.contains(&index) {
            0.45
        } else {
            0.13
        }
    }
}

pub(super) struct ViewState {
    camera: motion::Camera,
    history: Vec<(ExpansionTarget, motion::Camera)>,
    structure_focus: Option<String>,
    placed: HashMap<String, Point<Pixels>>,
}

struct LambdaGroup {
    owner: String,
    count: usize,
    top: f32,
    width: f32,
}

#[derive(Default)]
pub(super) struct Viewport {
    bounds: Bounds<Pixels>,
    offset: Point<Pixels>,
    zoom: f32,
    layout: HashMap<String, Point<Pixels>>,
    placed: HashMap<String, Point<Pixels>>,
    contexts: HashMap<usize, String>,
    overview: HashMap<String, (f32, f32)>,
    lambda_groups: Vec<LambdaGroup>,
    folded_groups: HashSet<String>,
    forks: HashSet<usize>,
    compact: HashSet<String>,
    call_lanes: HashMap<usize, f32>,
    automatic: bool,
    horizontal: bool,
    hierarchy: bool,
    structure_focus: Option<String>,
    root: Option<String>,
    focus: ExpansionFocus,
    motion: motion::GraphMotion,
    restore: Option<motion::Camera>,
    drag: Option<(Point<Pixels>, Option<String>)>,
}

impl Viewport {
    pub fn new() -> Self {
        let mut viewport = Self::default();
        viewport.reset();
        viewport
    }

    pub fn reset(&mut self) {
        self.focus = ExpansionFocus::default();
        if self.zoom == 0. {
            self.zoom = 1.;
            self.offset = point(px(24.), px(24.));
        }
        self.automatic = true;
        self.drag = None;
    }

    pub fn anchor(&mut self, key: &str) {
        self.motion.anchor = Some(key.to_owned());
    }

    pub fn expand_lambda_groups(&mut self) {
        self.folded_groups.clear();
    }

    pub fn follow_function(&mut self, key: String, opening: bool) {
        let target = ExpansionTarget::Function(key);
        if !opening
            && self
                .focus
                .history
                .last()
                .is_some_and(|(last, _)| *last != target)
        {
            self.focus
                .history
                .retain(|(previous, _)| *previous != target);
            return;
        }
        self.toggle_focus(target, opening);
    }

    pub fn follow_node(&mut self, key: &str, pinned: bool, cx: &App) {
        let Some(&position) = self.placed.get(key).or_else(|| self.layout.get(key)) else {
            return;
        };
        let before = self.camera();
        let mut destination = self.destination();
        let viewport = self.bounds.size;
        let bounds = Bounds::new(
            destination.offset + position * destination.zoom,
            size(
                px(self.node_width(key) * destination.zoom),
                px(self.node_height(key) * destination.zoom),
            ),
        );
        let mut offset = destination.offset;
        if bounds.left() < px(12.) || bounds.right() > viewport.width - px(12.) {
            offset.x += viewport.width / 2. - bounds.center().x;
        }
        if bounds.top() < px(32.) || bounds.bottom() > viewport.height - px(32.) {
            offset.y += viewport.height / 2. - bounds.center().y;
        }
        if offset != destination.offset {
            destination.offset = offset;
            destination.automatic = false;
            self.set_camera(destination);
            self.update_camera(pinned);
            self.move_camera(before, cx);
        }
    }

    pub fn clear_dragged_nodes(&mut self, pinned: &HashSet<String>) {
        self.placed.retain(|key, _| pinned.contains(key));
    }

    fn toggle_focus(&mut self, target: ExpansionTarget, opening: bool) {
        if opening {
            let previous = self.destination();
            self.focus.history.push((target, previous));
            self.automatic = true;
            self.restore = None;
            self.motion.interrupt_camera();
        } else if let Some(index) = self
            .focus
            .history
            .iter()
            .rposition(|(item, _)| item == &target)
        {
            self.restore = Some(self.focus.history[index].1);
            self.focus.history.truncate(index);
        }
    }

    fn fit_focus(&mut self, bounds: Bounds<Pixels>) {
        let width = (f32::from(self.bounds.size.width) - 42.).max(1.);
        let height = (f32::from(self.bounds.size.height) - 48.).max(1.);
        let scale =
            (width / f32::from(bounds.size.width)).min(height / f32::from(bounds.size.height));
        self.zoom = if self.single_column() {
            scale.clamp(1.08, 1.15)
        } else if self.hierarchy {
            scale.clamp(0.96, 1.35)
        } else {
            scale.clamp(1., 1.35)
        };
        self.offset = self.bounds.size.center() - bounds.center() * self.zoom;
        if bounds.size.width * self.zoom > px(width) {
            self.offset.x = px(21.) - bounds.origin.x * self.zoom;
        }
        if bounds.size.height * self.zoom > px(height) {
            self.offset.y = px(24.) - bounds.origin.y * self.zoom;
        }
        if let Some((target, _)) = self.focus.history.last() {
            let anchor = match target {
                ExpansionTarget::Function(key) => Some(key),
                ExpansionTarget::Path(_) => self
                    .structure_focus
                    .as_ref()
                    .filter(|key| self.hierarchy && self.focus.members.contains(*key)),
            };
            if let Some(position) = anchor
                .and_then(|key| self.placed.get(key).or_else(|| self.layout.get(key)))
                .copied()
            {
                if self.hierarchy && bounds.size.height * self.zoom > px(height) {
                    let target =
                        self.bounds.size.center().y - (position.y + px(HEIGHT / 2.)) * self.zoom;
                    self.offset.y = target.min(self.offset.y);
                }
                self.reveal(position);
            }
        }
    }

    fn camera(&self) -> motion::Camera {
        motion::Camera {
            offset: self.offset,
            zoom: self.zoom,
            automatic: self.automatic,
        }
    }

    pub fn destination(&self) -> motion::Camera {
        self.restore
            .or_else(|| self.motion.destination())
            .unwrap_or_else(|| self.camera())
    }

    pub fn state(&self) -> ViewState {
        ViewState {
            camera: self.destination(),
            history: self.focus.history.clone(),
            structure_focus: self.structure_focus.clone(),
            placed: self.placed.clone(),
        }
    }

    pub fn restore(&mut self, state: Option<ViewState>) {
        self.reset();
        self.motion.anchor = None;
        self.motion.interrupt_camera();
        if let Some(state) = state {
            self.restore = Some(state.camera);
            self.focus.history = state.history;
            self.structure_focus = state.structure_focus;
            self.placed = state.placed;
        } else {
            self.restore = None;
            self.structure_focus = None;
            self.placed.clear();
        }
    }

    pub fn changed_function(&mut self) {
        // A history jump may still be waiting for the destination buffer to parse.
        if self.restore.is_none() {
            self.reset();
        }
    }

    pub fn open_function(&mut self, key: &str) {
        self.reset();
        self.restore = None;
        self.anchor(key);
    }

    fn set_camera(&mut self, camera: motion::Camera) {
        self.offset = camera.offset;
        self.zoom = camera.zoom;
        self.automatic = camera.automatic;
    }

    fn move_camera(&mut self, previous: motion::Camera, cx: &App) {
        let target = self.camera();
        let mut current = self.motion.pan(previous, target, cx);
        current.automatic = target.automatic;
        self.set_camera(current);
    }

    fn tick(&mut self, window: &mut Window, cx: &App) {
        let mut camera = self.camera();
        if self.motion.advance(&mut camera, cx) {
            window.request_animation_frame();
        }
        self.set_camera(camera);
    }

    fn scroll(&mut self, event: &ScrollEvent) {
        let delta = event.delta.pixel_delta(px(16.));
        if delta == Point::default() {
            return;
        }
        // macOS reports both trackpads and conventional wheels as pointer input.
        if event.delta.precise() || event.source == ScrollSource::Touch || delta.y == px(0.) {
            self.motion.interrupt_camera();
            self.restore = None;
            self.automatic = false;
            self.offset += delta;
        } else {
            self.magnify(event.position, (f32::from(delta.y) * 0.004).exp());
        }
    }

    fn magnify(&mut self, position: Point<Pixels>, factor: f32) {
        if factor == 1. {
            return;
        }
        self.motion.interrupt_camera();
        self.restore = None;
        self.automatic = false;
        let new_zoom = (self.zoom * factor).clamp(0.12, 3.);
        let cursor = position - self.bounds.origin;
        self.offset = cursor - (cursor - self.offset) * (new_zoom / self.zoom);
        self.zoom = new_zoom;
    }

    fn single_column(&self) -> bool {
        !self.horizontal && self.bounds.size.width > px(0.) && self.bounds.size.width < px(640.)
    }

    fn card_width(&self) -> f32 {
        let width = f32::from(self.bounds.size.width);
        if width <= 0. {
            WIDTH
        } else if self.hierarchy {
            ((width - 16. - FOLDER_GAP * 2.) / 3.).clamp(124., WIDTH)
        } else if self.single_column() || self.horizontal {
            (width - 76.).clamp(WIDTH, 360.)
        } else {
            ((width - 118.) / 2.).clamp(WIDTH, 360.)
        }
    }

    fn node_width(&self, key: &str) -> f32 {
        if let Some(&(width, _)) = self.overview.get(key) {
            width
        } else if self.compact.contains(key) {
            (self.card_width() - BRANCH_GAP) / 2.
        } else {
            self.card_width()
        }
    }

    fn node_height(&self, key: &str) -> f32 {
        self.overview.get(key).map_or(HEIGHT, |&(_, height)| height)
    }

    fn node_bounds(&self, selection: Option<&HashSet<String>>) -> Option<Bounds<Pixels>> {
        let nodes = self
            .layout
            .iter()
            .filter(|(key, _)| selection.is_none_or(|keys| keys.contains(*key)))
            .map(|(key, position)| {
                let origin = *self.placed.get(key).unwrap_or(position);
                Bounds::new(
                    origin,
                    size(px(self.node_width(key)), px(self.node_height(key))),
                )
            })
            .reduce(|bounds, node| bounds.union(&node));
        if selection.is_some() {
            return nodes;
        }
        self.lambda_groups.iter().fold(nodes, |bounds, group| {
            let header = Bounds::new(point(px(0.), px(group.top)), size(px(group.width), px(30.)));
            Some(bounds.map_or(header, |bounds| bounds.union(&header)))
        })
    }

    fn center_on(&mut self, bounds: Bounds<Pixels>) {
        self.restore = None;
        self.automatic = false;
        self.offset = self.bounds.size.center() - bounds.center() * self.zoom;
    }

    fn constrain(&mut self, graph: Bounds<Pixels>) {
        fn axis(
            offset: Pixels,
            size: Pixels,
            start: Pixels,
            end: Pixels,
            margin: Pixels,
        ) -> Pixels {
            if end - start <= size {
                (size - start - end) / 2.
            } else {
                offset.clamp(size - end - margin, margin - start)
            }
        }

        let available = self.bounds.size;
        self.offset.x = axis(
            self.offset.x,
            available.width,
            graph.left(),
            graph.right(),
            px(if self.hierarchy { 14. } else { 36. }),
        );
        self.offset.y = axis(
            self.offset.y,
            available.height,
            graph.top(),
            graph.bottom(),
            px(26.),
        );
    }

    fn scroll_pinned(&mut self, event: &ScrollEvent) {
        let Some(graph) = self.node_bounds(None) else {
            return;
        };
        let mut delta = event.delta.pixel_delta(px(36.));
        if !event.delta.precise()
            && self.horizontal
            && graph.size.height <= self.bounds.size.height
            && delta.x == px(0.)
        {
            delta = point(delta.y, px(0.));
        }
        if delta == Point::default() {
            return;
        }
        let previous = self.offset;
        self.zoom = 1.;
        self.offset += delta;
        self.constrain(graph);
        if self.offset != previous {
            self.automatic = false;
            self.restore = None;
            self.motion.interrupt_camera();
        }
    }

    fn fit(&mut self, pinned: bool) {
        if self.bounds.size.width <= px(0.) || self.bounds.size.height <= px(0.) {
            return;
        }
        self.zoom = 1.;
        let Some(graph) = self.node_bounds(None) else {
            return;
        };
        self.automatic = true;
        if !pinned
            && !self.focus.members.is_empty()
            && let Some(mut bounds) = self.node_bounds(Some(&self.focus.members))
        {
            if self.single_column()
                && graph.size.width * 1.08 + px(42.) <= self.bounds.size.width
                && graph.size.height * 1.08 + px(48.) <= self.bounds.size.height
            {
                bounds = graph;
            }
            self.fit_focus(bounds);
            return;
        }

        // Keep text at its native size. A long flow scrolls along its overflow
        // axis, while shorter diagrams stay centered without horizontal drift.
        let target = if self.hierarchy {
            self.structure_focus.as_ref()
        } else {
            self.focus
                .history
                .last()
                .and_then(|(target, _)| match target {
                    ExpansionTarget::Function(key) => Some(key),
                    ExpansionTarget::Path(_) => None,
                })
        };
        let origin = target
            .and_then(|key| self.layout.get(key))
            .or_else(|| self.root.as_ref().and_then(|key| self.layout.get(key)))
            .or_else(|| {
                self.layout
                    .values()
                    .min_by_key(|position| (position.x, position.y))
            })
            .copied()
            .unwrap_or(graph.origin);
        self.offset =
            self.bounds.size.center() - origin - point(px(self.card_width() / 2.), px(HEIGHT / 2.));
        if self.in_overview() {
            self.offset.y = px(20.) - graph.top();
            self.reveal(origin);
        } else if self.hierarchy {
            self.offset.x = px(14.) - graph.left();
            self.reveal(origin);
        }
        self.constrain(graph);
    }

    fn update_camera(&mut self, pinned: bool) {
        if self.automatic || (pinned && self.zoom != 1.) {
            self.fit(pinned);
        } else if pinned && let Some(graph) = self.node_bounds(None) {
            self.constrain(graph);
        }
    }

    fn fit_to_screen(&mut self, cx: &App) {
        let before = self.camera();
        self.restore = None;
        self.drag = None;
        self.focus = ExpansionFocus::default();
        self.fit(true);
        self.move_camera(before, cx);
    }

    fn reveal(&mut self, position: Point<Pixels>) {
        let margin = px(14.);
        let origin = position * self.zoom + self.offset;
        let right = origin.x + px(self.card_width() * self.zoom) + margin;
        let bottom = origin.y + px(HEIGHT * self.zoom) + margin;
        if right > self.bounds.size.width {
            self.offset.x -= right - self.bounds.size.width;
        } else if origin.x < margin {
            self.offset.x += margin - origin.x;
        }
        if bottom > self.bounds.size.height {
            self.offset.y -= bottom - self.bounds.size.height;
        } else if origin.y < margin {
            self.offset.y += margin - origin.y;
        }
    }

    pub fn layout(&mut self, previous: &Graph, graph: &Graph, preferences: &Preferences, cx: &App) {
        let camera = self.camera();
        let old = std::mem::take(&mut self.layout);
        let restore = self.restore.take();
        if let Some(restored) = restore {
            self.set_camera(restored);
        } else if !self.automatic
            && let Some(target) = self.motion.destination()
        {
            self.set_camera(target);
        }
        self.root = graph
            .root
            .and_then(|index| graph.vertices.get(index))
            .map(|node| node.key.clone());
        self.focus.update(graph);
        self.contexts = symbol_contexts(graph);
        self.hierarchy = preferences.mode == Mode::Workspace;
        self.horizontal = self.hierarchy || preferences.horizontal;
        self.arrange(graph);
        self.space_around_placed_nodes();
        self.update_camera(preferences.pin_view);
        if let Some(key) = self.motion.anchor.as_ref()
            && graph.sections.contains_key(key)
            && let (Some(before), Some(after)) = (old.get(key), self.layout.get(key))
            && !self.placed.contains_key(key)
        {
            self.automatic = false;
            self.offset = camera.offset + (*before - *after) * camera.zoom;
            self.zoom = camera.zoom;
            if preferences.pin_view
                && let Some(bounds) = self.node_bounds(None)
            {
                self.constrain(bounds);
            }
        }
        if !preferences.pin_view
            && !self.automatic
            && restore.is_none()
            && self.hierarchy
            && self.motion.anchor.is_some()
            && let Some(key) = self.structure_focus.as_ref()
            && let Some(position) = self.layout.get(key)
        {
            self.reveal(*position);
        }
        self.motion
            .reflow(previous, &old, &self.layout, &self.placed, cx);
        if !old.is_empty() && !self.layout.is_empty() {
            self.move_camera(camera, cx);
        } else {
            self.motion.interrupt_camera();
        }
    }

    fn arrange(&mut self, graph: &Graph) {
        self.forks.clear();
        self.compact.clear();
        self.overview.clear();
        self.lambda_groups.clear();
        self.call_lanes.clear();
        if graph.overview
            && !self.horizontal
            && (graph.vertices.len() > 3 || !graph.lambda_owners.is_empty())
        {
            self.arrange_overview(graph);
            return;
        }
        if self.hierarchy {
            if let Some(anchor) = self.motion.anchor.as_ref()
                && let Some(parent) = graph
                    .vertices
                    .iter()
                    .position(|vertex| &vertex.key == anchor)
            {
                let folder = &graph.vertices[parent];
                let focus = graph
                    .edges
                    .iter()
                    .find(|edge| edge.from == parent)
                    .map(|edge| &graph.vertices[edge.to])
                    .unwrap_or(folder);
                self.structure_focus = Some(focus.key.clone());
            }
            self.layout_hierarchy(graph);
            return;
        }
        // A call and the next statement often have the same rank. Keep the active body together.
        let body = graph
            .root
            .and_then(|root| graph.vertices.get(root))
            .filter(|node| {
                node.kind == Kind::Function
                    && self.focus.members.is_empty()
                    && graph.vertices.iter().any(|vertex| !vertex.is_symbol())
            })
            .map(|node| ExpansionTarget::Function(node.key.clone()));
        let in_body = |node: &Vertex| {
            self.focus.members.contains(&node.key)
                || body.as_ref().is_some_and(|root| root.includes(node))
        };
        let focus_start = graph
            .vertices
            .iter()
            .filter(|node| in_body(node))
            .map(|node| node.rank)
            .min();
        let mut bias = vec![0.; graph.vertices.len()];
        let mut parents = vec![Vec::new(); graph.vertices.len()];
        let mut successors = vec![Vec::new(); graph.vertices.len()];
        for edge in &graph.edges {
            successors[edge.from].push(edge.to);
            if graph.vertices[edge.from].rank >= graph.vertices[edge.to].rank {
                continue;
            }
            parents[edge.to].push(edge.from);
            bias[edge.to] = match edge.label.as_str() {
                "True" => -0.2,
                "False" => 0.2,
                _ => 0.,
            };
        }
        let mut rows = collections::BTreeMap::<(bool, i32), Vec<usize>>::new();
        let narrow_body = self.single_column() && focus_start.is_some();
        let mut ready = collections::BTreeSet::new();
        let mut waiting = vec![0usize; graph.vertices.len()];
        for (id, vertex) in graph.vertices.iter().enumerate() {
            if narrow_body && in_body(vertex) {
                waiting[id] = parents[id]
                    .iter()
                    .filter(|&&parent| in_body(&graph.vertices[parent]))
                    .count();
                if waiting[id] == 0 {
                    ready.insert((vertex.site.span.start, id));
                }
                continue;
            }
            let after = focus_start.is_some_and(|start| vertex.rank >= start) && !in_body(vertex);
            rows.entry((after, vertex.rank)).or_default().push(id);
        }
        // Interleaving equal-depth branches in one column separates each step
        // from its successor. Prefer the earliest ready block, but wait for
        // both arms at a join and keep adjacent alternatives on a shared row.
        let mut row = focus_start.unwrap_or_default();
        let mut last_parent = None;
        while let Some((_, id)) = ready.pop_first() {
            let parent = match parents[id].as_slice() {
                [parent] if bias[id] != 0. => Some(*parent),
                _ => None,
            };
            if parent.is_none() || parent != last_parent {
                row += 1;
            }
            rows.entry((false, row)).or_default().push(id);
            last_parent = parent;
            for &child in &successors[id] {
                let next = &graph.vertices[child];
                if next.rank > graph.vertices[id].rank && waiting[child] > 0 {
                    waiting[child] -= 1;
                    if waiting[child] == 0 {
                        ready.insert((next.site.span.start, child));
                    }
                }
            }
        }
        let mut coordinates = vec![0.; graph.vertices.len()];
        let capacity = if self.horizontal {
            usize::MAX
        } else if self.single_column() {
            1
        } else {
            2
        };
        let spacing = if self.single_column() && graph.vertices.len() > 1 {
            let available = (f32::from(self.bounds.size.height) - 54.) / 1.08 - HEIGHT;
            (available / (graph.vertices.len() - 1) as f32).clamp(MIN_FLOW_ROW, ROW)
        } else {
            ROW
        };
        let column_width = self.card_width() + 42.;
        let max_columns = rows.values().map(Vec::len).max().unwrap_or(1).min(capacity);
        let mut lane = 0usize;
        self.layout.clear();
        for mut row in rows.into_values() {
            let average = |id: usize| -> f32 {
                let list = &parents[id];
                list.iter().map(|&id| coordinates[id]).sum::<f32>() / list.len().max(1) as f32
                    + bias[id]
            };
            row.sort_by(|&left, &right| average(left).total_cmp(&average(right)));
            // A guard's return and its continuation must not look like two
            // consecutive statements, even in the narrow right dock.
            if self.single_column()
                && self.placed.is_empty()
                && let [yes, no] = row.as_slice()
                && let [parent] = parents[*yes].as_slice()
                && parents[*no] == [*parent]
                && bias[*yes] < 0.
                && bias[*no] > 0.
                && matches!(graph.vertices[*parent].kind, Kind::Condition | Kind::Loop)
                && self
                    .layout
                    .get(&graph.vertices[*parent].key)
                    .is_some_and(|point| {
                        (point.y + px(spacing) - px(lane as f32 * spacing)).abs() < px(0.5)
                    })
            {
                let width = (self.card_width() - BRANCH_GAP) / 2.;
                let fits = |id: usize| {
                    let node = &graph.vertices[id];
                    (node.is_return()
                        || (!graph.sections.contains_key(&node.key)
                            && matches!(node.kind, Kind::Statement | Kind::Call | Kind::Jump)))
                        && node.title.chars().count() as f32 * 8.6
                            <= (width - if width < 150. { 34. } else { 60. }) * 1.8
                };
                let paired = fits(*yes)
                    && fits(*no)
                    && successors[*yes] == successors[*no]
                    && match successors[*yes].as_slice() {
                        [] => true,
                        [join] => {
                            graph.vertices[*join].rank == graph.vertices[*yes].rank + 1
                                && !graph.vertices[*join].is_symbol()
                        }
                        _ => false,
                    };
                let terminal = |id: usize| {
                    graph.vertices[id].is_return() && successors[id].is_empty() && fits(id)
                };
                if paired || terminal(*yes) || terminal(*no) {
                    self.forks.insert(*parent);
                    for (id, right) in [(*yes, false), (*no, true)] {
                        let key = graph.vertices[id].key.clone();
                        let short = paired || terminal(id);
                        let x = if right && short {
                            width + BRANCH_GAP
                        } else {
                            0.
                        };
                        let y = if short { lane } else { lane + 1 };
                        if short {
                            self.compact.insert(key.clone());
                        }
                        self.layout
                            .insert(key, point(px(x), px(y as f32 * spacing)));
                    }
                    lane += if paired || (terminal(*yes) && terminal(*no)) {
                        1
                    } else {
                        2
                    };
                    continue;
                }
            }
            for columns in row.chunks(capacity) {
                let indent = (max_columns - columns.len()) as f32 / 2.;
                for (column, &id) in columns.iter().enumerate() {
                    let x = indent + column as f32;
                    coordinates[id] = x;
                    let position = if self.horizontal {
                        point(px(lane as f32 * (column_width + 30.)), px(x * ROW))
                    } else {
                        point(px(x * column_width), px(lane as f32 * spacing))
                    };
                    self.layout.insert(graph.vertices[id].key.clone(), position);
                }
                lane += 1;
            }
        }
        if self.single_column() {
            self.arrange_call_lanes(graph);
        }
    }

    fn arrange_overview(&mut self, graph: &Graph) {
        self.layout.clear();
        let mut tiers = collections::BTreeMap::<i32, Vec<&Vertex>>::new();
        let mut groups = Vec::<(&str, Vec<&Vertex>)>::new();
        let mut owners = HashMap::<&str, usize>::default();
        for node in &graph.vertices {
            if let Some(owner) = graph.lambda_owners.get(&node.key) {
                let index = *owners.entry(owner).or_insert_with(|| {
                    groups.push((owner, Vec::new()));
                    groups.len() - 1
                });
                groups[index].1.push(node);
            } else {
                tiers.entry(node.rank).or_default().push(node);
            }
        }
        let available = (f32::from(self.bounds.size.width) - 44.).max(160.);
        let mut top = 0.;
        for nodes in tiers.values() {
            self.place_rows(nodes, available, &mut top, false);
            top += 6.;
        }
        for (owner, nodes) in groups {
            self.lambda_groups.push(LambdaGroup {
                owner: owner.to_owned(),
                top,
                width: available,
                count: nodes.len(),
            });
            top += 36.;
            if !self.folded_groups.contains(owner) {
                self.place_rows(&nodes, available, &mut top, true);
            }
        }
    }

    fn place_rows(&mut self, nodes: &[&Vertex], available: f32, top: &mut f32, lambda: bool) {
        let gap = 14.;
        let columns = (((available + gap) / 198.) as usize)
            .max(1)
            .min(nodes.len());
        let width = ((available + gap) / columns as f32 - gap).min(338.);
        let height = if lambda { 40. } else { HEIGHT };
        for row in nodes.chunks(columns) {
            let left = (available - (width + gap) * row.len() as f32 + gap) / 2.;
            for (column, node) in row.iter().enumerate() {
                self.overview.insert(node.key.clone(), (width, height));
                self.layout.insert(
                    node.key.clone(),
                    point(px(left + column as f32 * (width + gap)), px(*top)),
                );
            }
            *top += height + if lambda { 10. } else { 18. };
        }
    }

    fn in_overview(&self) -> bool {
        !self.overview.is_empty() || !self.lambda_groups.is_empty()
    }

    fn overview_route(
        &self,
        from: &Vertex,
        to: &Vertex,
        bounds: Bounds<Pixels>,
    ) -> Vec<Point<Pixels>> {
        let a = self.position(from);
        let b = self.position(to);
        let start = a + point(
            px(self.node_width(&from.key) / 2.),
            px(self.node_height(&from.key)),
        );
        let end = b + point(px(self.node_width(&to.key) / 2.), px(0.));
        if end.y > start.y && end.y - start.y <= px(24.) {
            let middle = (start.y + end.y) / 2.;
            return vec![start, point(start.x, middle), point(end.x, middle), end];
        }
        let lane = if end.x < bounds.center().x {
            bounds.left() - px(11.)
        } else {
            bounds.right() + px(11.)
        };
        let leave = start.y + px(5.);
        let enter = end.y - px(5.);
        vec![
            start,
            point(start.x, leave),
            point(lane, leave),
            point(lane, enter),
            point(end.x, enter),
            end,
        ]
    }

    fn arrange_call_lanes(&mut self, graph: &Graph) {
        // Calls from a single statement can share a trunk. Overlapping
        // calls from different statements need separate paths to their targets.
        let mut spans = HashMap::<usize, (Pixels, Pixels)>::default();
        for edge in &graph.edges {
            if edge.site.is_none() {
                continue;
            }
            let start = self.layout[&graph.vertices[edge.from].key].y;
            let end = self.layout[&graph.vertices[edge.to].key].y;
            if end - start > px(ROW + 1.) {
                let span = spans.entry(edge.from).or_insert((start, end));
                span.1 = span.1.max(end);
            }
        }
        let mut spans = spans.into_iter().collect::<Vec<_>>();
        spans.sort_by_key(|&(id, (start, _))| (start, id));
        let offsets = [-24., 24., -13., 13., -33., 33.];
        let mut ends = [px(0.); 6];
        for (id, (start, end)) in spans {
            let lane = ends
                .iter()
                .position(|&last| last <= start)
                .or_else(|| {
                    ends.iter()
                        .enumerate()
                        .min_by_key(|(_, last)| **last)
                        .map(|(index, _)| index)
                })
                .unwrap_or_default();
            self.call_lanes.insert(id, offsets[lane]);
            ends[lane] = ends[lane].max(end);
        }
    }

    fn space_around_placed_nodes(&mut self) {
        if self.placed.is_empty() {
            return;
        }
        let width = px(self.card_width() + 12.);
        let mut fixed = Vec::new();
        let mut movable = Vec::new();
        for (key, position) in &mut self.layout {
            if let Some(placed) = self.placed.get(key) {
                *position = *placed;
                fixed.push(*placed);
            } else {
                movable.push(position);
            }
        }
        if fixed.is_empty() {
            return;
        }
        fixed.sort_unstable_by_key(|position| position.y);
        movable.sort_unstable_by_key(|position| position.y);

        // Centered rows can straddle two columns, so reserve space across the whole card width.
        let mut next_row = collections::BTreeMap::<Pixels, Pixels>::new();
        let height = px(HEIGHT + 12.);
        for position in movable {
            for (_, bottom) in next_row.range(position.x - width..position.x + width) {
                position.y = position.y.max(*bottom);
            }
            let first = fixed.partition_point(|node| node.y + height <= position.y);
            for obstacle in fixed.iter().skip(first) {
                if obstacle.y >= position.y + height {
                    break;
                }
                if (obstacle.x - position.x).abs() < width {
                    position.y = position.y.max(obstacle.y + height);
                }
            }
            next_row.insert(position.x, position.y + height);
        }
    }

    fn layout_hierarchy(&mut self, graph: &Graph) {
        let mut children = vec![Vec::new(); graph.vertices.len()];
        for edge in &graph.edges {
            if edge.label == "Contains" {
                children[edge.from].push(edge.to);
            }
        }
        let mut pending: Vec<_> = graph
            .vertices
            .iter()
            .enumerate()
            .rev()
            .filter_map(|(id, vertex)| (vertex.rank == 0).then_some(id))
            .collect();
        let mut rows = vec![0_f32; graph.vertices.len()];
        let mut next = 0.;
        while let Some(id) = pending.pop() {
            if children[id].is_empty() {
                rows[id] = next;
                next += 1.;
            } else {
                pending.extend(children[id].iter().rev().copied());
            }
        }
        self.layout.clear();
        for (id, node) in graph.vertices.iter().enumerate().rev() {
            if let (Some(first), Some(last)) = (children[id].first(), children[id].last()) {
                rows[id] = rows[*first] + ((rows[*last] - rows[*first]) / 2.).min(2.);
            }
            let column = self.card_width() + FOLDER_GAP;
            let position = point(px(node.rank as f32 * column), px(rows[id] * WORKSPACE_ROW));
            self.layout.insert(node.key.clone(), position);
        }
    }

    fn position(&self, vertex: &analysis::Vertex) -> Point<Pixels> {
        let target = self
            .placed
            .get(&vertex.key)
            .or_else(|| self.layout.get(&vertex.key))
            .copied()
            .unwrap_or_default();
        self.motion.position(&vertex.key, target)
    }
}

impl CodeFlow {
    fn toggle_group(&mut self, key: &str, path: PathBuf, opening: bool, cx: &mut Context<Self>) {
        if opening && let Some(&entry) = self.map.unloaded.get(&path) {
            self.project.update(cx, |project, cx| {
                if let Some(tree) = project.worktree_id_for_entry(entry, cx)
                    && let Some(task) = project.expand_entry(tree, entry, cx)
                {
                    task.detach_and_log_err(cx);
                }
            });
        }
        self.viewport.anchor(key);
        self.viewport
            .toggle_focus(ExpansionTarget::Path(path.clone()), opening);
        self.map.set_open(path, opening);
        self.refresh_map(cx);
    }

    fn toggle_body(&mut self, key: &str, cx: &mut Context<Self>) {
        if self.cursor_expansion.function.as_deref() == Some(key) {
            self.cursor_expansion.function = None;
        }
        if self.cursor_expansion.section.as_deref() == Some(key) {
            self.cursor_expansion.section = None;
        }
        let opening = !self.expanded.remove(key);
        if opening {
            self.expanded.insert(key.to_owned());
        }
        self.viewport.anchor(key);
        if !self.graph.sections.contains_key(key) {
            self.viewport
                .toggle_focus(ExpansionTarget::Function(key.to_owned()), opening);
        }
        self.render_project(cx);
    }

    fn node_menu(
        &self,
        index: usize,
        vertex: &Vertex,
        cx: &Context<Self>,
    ) -> ui::RightClickMenu<ContextMenu> {
        let handle = cx.weak_entity();
        let key = vertex.key.clone();
        let function = vertex.kind == Kind::Function;
        right_click_menu(("node-menu", index)).maybe_menu(move |window, cx| {
            let panel = handle.upgrade()?;
            let this = panel.read(cx);
            let keys = if this.selected.contains(&key) {
                this.selected.clone()
            } else {
                HashSet::from_iter([key.clone()])
            };
            let pin = !keys.is_subset(&this.pinned);
            let label = match (pin, keys.len() == 1) {
                (true, true) => "Pin node",
                (false, true) => "Unpin node",
                (true, false) => "Pin selected nodes",
                (false, false) => "Unpin selected nodes",
            };
            let mode = this.graph_mode;
            let section = this.graph.sections.contains_key(&key);
            let can_expand = mode == Mode::Flow && (function || section);
            let expanded = this.expanded.contains(&key);
            let key = key.clone();
            Some(ContextMenu::build(window, cx, move |mut menu, _, _| {
                if can_expand {
                    let panel = panel.clone();
                    let title = match (section, expanded) {
                        (true, true) => "Collapse statements",
                        (true, false) => "Expand statements",
                        (false, true) => "Collapse function",
                        (false, false) => "Expand function",
                    };
                    menu = menu.entry(title, None, move |_, cx| {
                        panel.update(cx, |panel, cx| {
                            if panel.graph_mode == mode && panel.expanded.contains(&key) == expanded
                            {
                                panel.toggle_body(&key, cx);
                            }
                        });
                    });
                }
                menu.entry(label, None, move |_, cx| {
                    panel.update(cx, |panel, cx| {
                        if panel.graph_mode == mode {
                            panel.pin_nodes(&keys, pin, cx);
                        }
                    });
                })
            }))
        })
    }

    fn pin_nodes(&mut self, keys: &HashSet<String>, pin: bool, cx: &mut Context<Self>) {
        for vertex in &self.graph.vertices {
            let key = &vertex.key;
            if !keys.contains(key) {
                continue;
            }
            if pin {
                let position = self.viewport.position(vertex);
                self.viewport.motion.interrupt_node(key);
                self.viewport.placed.insert(key.clone(), position);
                self.pinned.insert(key.clone());
            } else if self.pinned.remove(key) {
                self.viewport.placed.remove(key);
            }
        }
        self.viewport
            .layout(&self.graph, &self.graph, &self.preferences, cx);
        cx.notify();
    }

    fn toolbar(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let mode = self.preferences.mode;
        let selected = usize::from(mode != Mode::Flow);
        let panel = cx.weak_entity();
        let more = PopoverMenu::new("code-flow-more")
            .trigger_with_tooltip(
                Button::new("code-flow-more-trigger", "More")
                    .label_size(LabelSize::Small)
                    .end_icon(
                        Icon::new(IconName::ChevronDown)
                            .size(IconSize::XSmall)
                            .color(Color::Muted),
                    )
                    .toggle_state(selected == 1),
                Tooltip::text("Data flow and dependencies"),
            )
            .menu(move |window, cx| {
                Some(ContextMenu::build(window, cx, |mut menu, _, _| {
                    for (target, label) in [(Mode::Data, "Data"), (Mode::Dependencies, "Deps")] {
                        let panel = panel.clone();
                        menu = menu.toggleable_entry(
                            label,
                            mode == target,
                            IconPosition::End,
                            None,
                            move |window, cx| {
                                panel
                                    .update(cx, |panel, cx| panel.switch_tab(target, window, cx))
                                    .log_err();
                            },
                        );
                    }
                    menu
                }))
            })
            .anchor(gpui::Anchor::TopRight);

        self.mode_indicator
            .row(selected, cx)
            .flex_wrap()
            .gap_0p5()
            .p_1()
            .border_b_1()
            .border_color(cx.theme().colors().border)
            .child(
                Button::new("Flow", "Flow")
                    .tooltip(Tooltip::text("Callers, control flow and callees"))
                    .label_size(LabelSize::Small)
                    .toggle_state(mode == Mode::Flow)
                    .on_click(cx.listener(|this, _, window, cx| {
                        this.switch_tab(Mode::Flow, window, cx);
                    })),
            )
            .child(more)
            .child(div().flex_1())
            .when_some(
                self.source
                    .as_ref()
                    .filter(|source| mode == Mode::Flow && !source.functions.is_empty()),
                |row, source| row.child(self.function_menu(source, cx)),
            )
            .when(
                mode == Mode::Flow
                    && self.index_remaining > 0
                    && self.viewport.bounds.size.width >= px(390.),
                |row| {
                    row.child(
                        self.index_progress
                            .bar(self.index_remaining, cx.theme().colors().text_accent),
                    )
                },
            )
            .when(self.viewport.bounds.size.width >= px(368.), |row| {
                let label = match mode {
                    Mode::Workspace => return row,
                    Mode::Data => "Data".to_owned(),
                    Mode::Dependencies => "Deps".to_owned(),
                    Mode::Flow if !self.all_functions && self.current.is_some() => {
                        format!("Depth {}", self.preferences.depth)
                    }
                    Mode::File | Mode::Flow => return row,
                };
                row.child(
                    div()
                        .pr_2()
                        .child(Label::new(label).color(Color::Muted).size(LabelSize::Small)),
                )
            })
    }

    fn function_menu(&self, source: &Arc<Source>, cx: &Context<Self>) -> impl IntoElement {
        let lambdas = source.lambda_count;
        let functions = source.functions.len() - lambdas;
        let all = self.all_functions;
        let label = if all && lambdas > 0 {
            if self.viewport.bounds.size.width >= px(390.) {
                format!("All functions · {functions} + {lambdas} λ")
            } else {
                format!("All · {functions} + {lambdas} λ")
            }
        } else if all {
            format!("All functions · {functions}")
        } else {
            source
                .at(self.cursor_offset())
                .map(|function| {
                    if let Some(label) = &function.callback_label {
                        return format!("λ {label}");
                    }
                    function
                        .name
                        .rsplit("::")
                        .next()
                        .unwrap_or(&function.name)
                        .to_owned()
                })
                .unwrap_or_else(|| "Choose function".into())
        };
        let panel = cx.weak_entity();
        let source = source.clone();
        let path = self.path.clone();
        let selected = self.current;
        PopoverMenu::new("flow-function-picker")
            .trigger_with_tooltip(
                Button::new("flow-symbols", label)
                    .truncate(true)
                    .label_size(LabelSize::Small)
                    .end_icon(
                        Icon::new(IconName::ChevronDown)
                            .size(IconSize::XSmall)
                            .color(Color::Muted),
                    ),
                Tooltip::text("Choose a function or lambda in this file"),
            )
            .menu(move |window, cx| {
                Some(ContextMenu::build(window, cx, |mut menu, _, _| {
                    let overview = panel.clone();
                    menu = menu
                        .toggleable_entry(
                            "All functions",
                            all,
                            IconPosition::End,
                            None,
                            move |window, cx| {
                                overview
                                    .update(cx, |panel, cx| panel.show_all_functions(window, cx))
                                    .log_err();
                            },
                        )
                        .separator();
                    for (lambda, header) in [
                        (false, format!("Functions ({functions})")),
                        (true, format!("Lambdas ({lambdas})")),
                    ] {
                        let mut group = source
                            .functions
                            .iter()
                            .filter(|function| function.lambda == lambda)
                            .peekable();
                        if group.peek().is_none() {
                            continue;
                        }
                        menu = menu.header(header);
                        for function in group {
                            let line = source
                                .lines
                                .partition_point(|&offset| offset <= function.name_range.start);
                            let node = Vertex::function(&path, function, 0);
                            let panel = panel.clone();
                            menu = menu.toggleable_entry(
                                function.callback_label.as_ref().map_or_else(
                                    || format!("L{line}  {}", node.title),
                                    |label| format!("L{line}  λ {label}"),
                                ),
                                !all && selected == Some(function.span.start),
                                IconPosition::End,
                                None,
                                move |window, cx| {
                                    panel
                                        .update(cx, |panel, cx| {
                                            if panel.path == node.site.path {
                                                panel.open_function(
                                                    node.key.clone(),
                                                    node.site.clone(),
                                                    window,
                                                    cx,
                                                );
                                            }
                                        })
                                        .log_err();
                                },
                            );
                        }
                    }
                    menu
                }))
            })
            .anchor(gpui::Anchor::TopRight)
    }

    fn call_site_menu(
        &self,
        index: usize,
        sites: &[usize],
        caption: &str,
        color: Hsla,
        cx: &Context<Self>,
    ) -> impl IntoElement {
        let graph = self.graph.clone();
        let sites = sites.to_vec();
        let panel = cx.weak_entity();
        PopoverMenu::new(("call-sites", index))
            .trigger(
                Button::new(("call-sites-trigger", index), caption.to_owned())
                    .label_size(LabelSize::Small)
                    .color(Color::Custom(color))
                    .end_icon(
                        Icon::new(IconName::ChevronDown)
                            .size(IconSize::XSmall)
                            .color(Color::Custom(color)),
                    ),
            )
            .menu(move |window, cx| {
                Some(ContextMenu::build(window, cx, |mut menu, _, _| {
                    for &id in &sites {
                        let edge = &graph.edges[id];
                        let (Some(site), Some(line)) = (edge.site.clone(), edge.line) else {
                            continue;
                        };
                        let panel = panel.clone();
                        let label = match edge.column {
                            Some(column) => format!("{} · {line}:{column}", site_name(&site)),
                            None => format!("{} · Line {line}", site_name(&site)),
                        };
                        menu = menu.entry(label, None, move |window, cx| {
                            panel
                                .update(cx, |panel, cx| panel.jump(site.clone(), true, window, cx))
                                .log_err();
                        });
                    }
                    menu
                }))
            })
    }

    fn surface(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let view = &self.viewport;
        let zoom = view.zoom;
        let card_width = view.card_width();
        let panel = cx.entity().downgrade();
        let colors = cx.theme().colors();
        let mut surface = div()
            .id("code-flow-surface")
            .flex_1()
            .w_full()
            .relative()
            .overflow_hidden()
            .on_scroll(cx.listener(|this, event: &ScrollEvent, _, cx| {
                if this.preferences.pin_view {
                    this.viewport.scroll_pinned(event);
                } else {
                    this.viewport.scroll(event);
                }
                cx.stop_propagation();
                cx.notify();
            }))
            .on_pinch(cx.listener(|this, event: &PinchEvent, _, cx| {
                if !this.preferences.pin_view {
                    this.viewport.magnify(event.position, 1. + event.delta);
                    cx.notify();
                }
                cx.stop_propagation();
            }))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|this, event: &MouseDownEvent, _, cx| {
                    if !this.preferences.pin_view {
                        this.viewport.drag = Some((event.position, None));
                        cx.notify();
                    }
                }),
            )
            .on_mouse_move(cx.listener(|this, event: &MouseMoveEvent, _, cx| {
                if this.preferences.pin_view || event.pressed_button != Some(MouseButton::Left) {
                    this.viewport.drag = None;
                    return;
                }
                if let Some((start, key)) = &mut this.viewport.drag {
                    this.viewport.motion.interrupt_camera();
                    this.viewport.restore = None;
                    let delta = event.position - *start;
                    *start = event.position;
                    if let Some(key) = key.as_ref()
                        && let Some(initial) = this.viewport.layout.get(key)
                    {
                        let start = this.viewport.motion.position(key, *initial);
                        this.viewport.motion.interrupt_node(key);
                        this.viewport.placed.entry(key.clone()).or_insert(start);
                    }
                    if let Some(key) = key {
                        if let Some(position) = this.viewport.placed.get_mut(key) {
                            *position += delta / this.viewport.zoom;
                        }
                    } else {
                        this.viewport.automatic = false;
                        this.viewport.offset += delta;
                    }
                    cx.notify();
                }
            }))
            .on_mouse_up(
                MouseButton::Left,
                cx.listener(|this, _: &MouseUpEvent, _, _| this.viewport.drag = None),
            )
            .child(
                canvas(
                    move |bounds, window, cx| {
                        panel
                            .update(cx, |this, cx| {
                                let resized = this.viewport.bounds.size != bounds.size;
                                let old_width = this.viewport.card_width();
                                let single_column = this.viewport.single_column();
                                this.viewport.bounds = bounds;
                                if resized {
                                    if this.viewport.card_width() != old_width
                                        || this.viewport.single_column()
                                        || single_column
                                    {
                                        this.viewport.arrange(&this.graph);
                                        this.viewport.space_around_placed_nodes();
                                    }
                                    if this.preferences.pin_view || this.viewport.automatic {
                                        let before = this.viewport.camera();
                                        this.viewport.update_camera(this.preferences.pin_view);
                                        if this.preferences.pin_view {
                                            this.viewport.motion.interrupt_camera();
                                        } else if this.viewport.motion.destination().is_some() {
                                            this.viewport.move_camera(before, cx);
                                        }
                                    }
                                    let panel = cx.weak_entity();
                                    window.on_next_frame(move |_, cx| {
                                        panel.update(cx, |_, cx| cx.notify()).log_err();
                                    });
                                }
                            })
                            .log_err();
                    },
                    |_, _, _, _| {},
                )
                .absolute()
                .size_full(),
            );

        let status = cx.theme().status();
        let mut paths = Vec::new();
        let mut labels = Vec::new();
        let visible = Bounds::new(Point::default(), view.bounds.size);
        let mut occupied: Vec<_> = self
            .graph
            .vertices
            .iter()
            .filter(|node| view.layout.contains_key(&node.key))
            .map(|node| {
                Bounds::new(
                    view.offset + view.position(node) * zoom,
                    size(
                        px(view.node_width(&node.key) * zoom),
                        px(view.node_height(&node.key) * zoom),
                    ),
                )
            })
            .filter(|bounds| bounds.intersects(&visible))
            .collect();
        occupied.extend(view.lambda_groups.iter().map(|group| {
            Bounds::new(
                view.offset + point(px(0.), px(group.top)) * zoom,
                size(px(group.width * zoom), px(30. * zoom)),
            )
        }));
        let mut related = HashSet::default();
        let mut counts = HashMap::default();
        let file_view = self.graph_mode == Mode::File;
        let call_graph = matches!(self.graph_mode, Mode::Flow | Mode::File);
        let mut grouped = HashMap::default();
        let mut call_lines = HashMap::<usize, Vec<usize>>::default();
        let mut incoming = vec![0usize; self.graph.vertices.len()];
        let mut outgoing = vec![0usize; self.graph.vertices.len()];
        for (index, edge) in self.graph.edges.iter().enumerate() {
            if call_graph && edge.site.is_some() {
                let first = *grouped
                    .entry((edge.from, edge.to, edge.label.as_str()))
                    .or_insert(index);
                call_lines.entry(first).or_default().push(index);
                if first != index {
                    continue;
                }
            }
            *counts.entry((edge.from, edge.to)).or_insert(0usize) += 1;
            incoming[edge.to] += 1;
            outgoing[edge.from] += 1;
        }
        let mut occurrences = HashMap::default();
        let graph_bounds = view.node_bounds(None).unwrap_or_default();

        for (index, edge) in self.graph.edges.iter().enumerate() {
            if call_graph && edge.site.is_some() && !call_lines.contains_key(&index) {
                continue;
            }
            let from = &self.graph.vertices[edge.from];
            let to = &self.graph.vertices[edge.to];
            if view.in_overview()
                && (!view.layout.contains_key(&from.key) || !view.layout.contains_key(&to.key))
            {
                continue;
            }
            let connected = self
                .hover
                .is_some_and(|id| id == edge.from || id == edge.to);
            let highlighted = connected
                || (self.hover.is_none()
                    && (self.selected.contains(&from.key) || self.selected.contains(&to.key)));
            if call_graph && edge.site.is_some() && !highlighted && !view.focus.members.is_empty() {
                let on_screen = |vertex: &Vertex| {
                    let top = view.offset.y + view.position(vertex).y * zoom;
                    top < visible.bottom()
                        && top + px(view.node_height(&vertex.key) * zoom) > px(0.)
                };
                if !on_screen(from) && !on_screen(to) {
                    continue;
                }
            }
            let nested = self.graph.lambda_owners.contains_key(&from.key)
                || self.graph.lambda_owners.contains_key(&to.key);
            if view.in_overview() && nested && !highlighted {
                continue;
            }
            let background_link =
                (file_view || self.graph.overview) && self.graph.vertices.len() > 8 && !highlighted;
            if connected {
                related.insert(edge.from);
                related.insert(edge.to);
            }
            let reverse =
                to.rank <= from.rank && (matches!(to.kind, Kind::Loop) || edge.from == edge.to);
            let argument = edge.label.starts_with("Passed to ") || edge.label == "Reference";
            let call_color = if argument {
                status.info
            } else if edge.uncertain {
                status.warning
            } else {
                colors.text_accent
            };
            let line_label;
            let (color, dashed, caption) = match edge.label.as_str() {
                _ if background_link && edge.site.is_some() => (call_color, edge.uncertain, ""),
                _ if background_link => (colors.text_muted, edge.uncertain, ""),
                _ if call_graph && edge.site.is_some() => {
                    let action = match edge.label.as_str() {
                        "Caller" | "Callee" | "Call" => "Calls",
                        _ => &edge.label,
                    };
                    let sites = &call_lines[&index];
                    let mut lines = sites
                        .iter()
                        .filter_map(|&id| self.graph.edges[id].line)
                        .collect::<Vec<_>>();
                    lines.sort_unstable();
                    lines.dedup();
                    line_label = match lines.as_slice() {
                        [] => action.to_owned(),
                        [one] if sites.len() > 1 => format!("{action} ×{} · L{one}", sites.len()),
                        [one] => format!("{action} · L{one}"),
                        [first, second] if !argument => format!("{action} · L{first}, {second}"),
                        _ => format!("{action} ×{}", sites.len()),
                    };
                    (call_color, edge.uncertain, line_label.as_str())
                }
                _ if reverse && edge.label.is_empty() => (status.modified, false, "Loop back"),
                "False" if reverse && from.kind == Kind::Loop => (status.modified, false, "Exit ↻"),
                "Contains" | "" => (colors.text_muted, false, ""),
                "True" => (
                    status.success,
                    false,
                    if from.kind == Kind::Loop {
                        "Loop"
                    } else {
                        "True"
                    },
                ),
                "False" => (
                    status.error,
                    true,
                    if from.kind == Kind::Loop {
                        "Exit"
                    } else {
                        "False"
                    },
                ),
                _ if edge.uncertain => (status.warning, true, edge.label.as_str()),
                _ => (colors.text_accent, false, edge.label.as_str()),
            };
            let multiple = call_lines
                .get(&index)
                .filter(|lines| lines.len() > 1 && zoom >= 0.85);
            let focus_opacity = if view.hierarchy || connected {
                1.
            } else {
                view.focus
                    .opacity(edge.from, &from.key)
                    .min(view.focus.opacity(edge.to, &to.key))
            };
            let opacity = view.motion.edge_opacity(&from.key, &to.key) * focus_opacity;
            if opacity < 0.1 {
                continue;
            }
            let color = color.opacity(
                opacity
                    * if self.hover.is_some() && !connected {
                        0.24
                    } else if background_link {
                        0.48
                    } else if highlighted {
                        1.
                    } else {
                        0.82
                    },
            );
            let count = counts[&(edge.from, edge.to)];
            let order = occurrences.entry((edge.from, edge.to)).or_insert(0usize);
            let shift = ((*order as f32 + 0.5) / count as f32 - 0.5)
                * if view.horizontal {
                    HEIGHT * 0.7
                } else {
                    card_width * 0.8
                };
            *order += 1;
            let delta = if view.horizontal {
                point(px(0.), px(shift))
            } else {
                point(px(shift), px(0.))
            };
            let origin = view.position(from) + delta;
            let target = view.position(to) + delta;
            let branch = call_graph
                && edge.site.is_some()
                && view.single_column()
                && origin.x == target.x
                && target.y - origin.y >= px(MIN_FLOW_ROW - 1.)
                && (incoming[edge.to] > 1
                    || outgoing[edge.from] > 1
                    || target.y - origin.y > px(ROW + 1.));
            let toward_root = incoming[edge.to] > 1
                && (outgoing[edge.from] == 1 || self.graph.root == Some(edge.to));
            let fork = view.forks.contains(&edge.from)
                && matches!(edge.label.as_str(), "True" | "False")
                && edge.site.is_none();
            // In a vertical body, the right edge is already used by the
            // short-circuit branch. Keep repeated calls on the opposite side.
            let side_call = call_graph
                && edge.site.is_some()
                && incoming[edge.to] > 1
                && !view.horizontal
                && !view.in_overview()
                && origin.x == target.x
                && target.y > origin.y
                && graph_bounds.size.width <= px(card_width + 1.)
                && view.bounds.size.width >= px(card_width + 256.);
            let path = if view.in_overview() {
                view.overview_route(from, to, graph_bounds)
            } else if side_call {
                let source = origin + point(px(0.), px(HEIGHT / 2.));
                let sink = target + point(px(0.), px(HEIGHT / 2.));
                let lane = origin.x - px(66.);
                vec![source, point(lane, source.y), point(lane, sink.y), sink]
            } else if fork {
                fork_route(
                    origin,
                    target,
                    card_width,
                    view.node_width(&to.key),
                    edge.label == "True",
                )
            } else if view.compact.contains(&from.key) {
                let start = origin + point(px(view.node_width(&from.key) / 2.), px(HEIGHT));
                let end = target + point(px(view.node_width(&to.key) / 2.), px(0.));
                let middle = (start.y + end.y) / 2.;
                vec![start, point(start.x, middle), point(end.x, middle), end]
            } else if branch {
                let lane = view.call_lanes.get(&edge.from).copied().unwrap_or(-24.);
                call_branch(origin, target, card_width, toward_root, lane)
            } else {
                route(
                    view,
                    origin,
                    target,
                    graph_bounds,
                    index,
                    edge.label.as_str(),
                )
            };
            let points: Vec<_> = path
                .into_iter()
                .map(|position| view.offset + position * zoom)
                .collect();
            if view.bounds.size.width > px(0.)
                && (points.iter().all(|p| p.y < px(0.))
                    || points.iter().all(|p| p.y > view.bounds.size.height)
                    || points.iter().all(|p| p.x < px(0.))
                    || points.iter().all(|p| p.x > view.bounds.size.width))
            {
                continue;
            }
            let call_hint = (!background_link && call_graph && edge.site.is_some()).then(|| {
                let file = site_name(&from.site);
                let lines = call_lines[&index]
                    .iter()
                    .filter_map(|&id| self.graph.edges[id].line)
                    .map(|line| line.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                SharedString::from(format!("{} → {}\n{file} · {lines}", from.title, to.title))
            });
            if !background_link && let Some(site) = &edge.site {
                for (segment, pair) in points.windows(2).enumerate() {
                    let site = site.clone();
                    let start = pair[0];
                    let end = pair[1];
                    surface = surface.child(
                        div()
                            .id(("edge", index * 8 + segment))
                            .when_some(call_hint.clone(), |line, hint| {
                                line.tooltip(Tooltip::text(hint))
                            })
                            .absolute()
                            .left(start.x.min(end.x) - px(4.))
                            .top(start.y.min(end.y) - px(4.))
                            .w((start.x - end.x).abs() + px(8.))
                            .h((start.y - end.y).abs() + px(8.))
                            .cursor_pointer()
                            .on_mouse_down(
                                MouseButton::Left,
                                cx.listener(move |this, _, window, cx| {
                                    cx.stop_propagation();
                                    this.jump(site.clone(), true, window, cx);
                                }),
                            ),
                    );
                }
            }
            let mut anchors = Vec::new();
            let side = (view.single_column() || view.hierarchy)
                && points.len() == 4
                && points[0].x != points[1].x;
            let caption = if side || view.hierarchy {
                caption.strip_prefix("Calls ").unwrap_or(caption)
            } else {
                caption
            };
            if !caption.is_empty() && zoom > 0.42 && focus_opacity >= 0.4 {
                let middle = (points[1] + points[2]) / 2.;
                if fork || side_call {
                    anchors.push(points[1]);
                }
                if branch {
                    anchors.push(if toward_root {
                        (points[1] + points[2]) / 2.
                    } else {
                        (points[2] + points[3]) / 2.
                    });
                }
                if side {
                    let gap = px(if view.hierarchy { WORKSPACE_ROW } else { ROW } * zoom / 2.);
                    let delta = if points[1].y < points[2].y { gap } else { -gap };
                    anchors.push(point(points[1].x, points[1].y + delta));
                    anchors.push(point(points[2].x, points[2].y - delta));
                }
                if points.len() > 4 && reverse {
                    anchors.push((points[2] + points[3]) / 2.);
                }
                if points.len() > 4 && caption.starts_with('×') {
                    anchors.push((points[2] + points[3]) / 2.);
                }
                anchors.push(middle);
                if view.hierarchy && caption.starts_with('×') {
                    anchors.push(points[1]);
                    anchors.push(points[points.len() - 2]);
                }
                for pair in points[1..points.len() - 1].windows(2) {
                    anchors.push(pair[0] + (pair[1] - pair[0]) * 0.25);
                    anchors.push(pair[0] + (pair[1] - pair[0]) * 0.75);
                }
            }
            paths.push((points, color, highlighted, dashed));
            if !anchors.is_empty() {
                let width = (caption
                    .chars()
                    .map(|ch| {
                        if ch.is_ascii() || ch == '×' {
                            7.0_f32
                        } else {
                            12.
                        }
                    })
                    .sum::<f32>()
                    + if multiple.is_some() { 30. } else { 12. })
                .min(240.)
                    * zoom;
                let badge_size = size(px(width), px(20. * zoom));
                let padding = badge_size.center().x + px(3.);
                if visible.size.width < padding * 2. {
                    continue;
                }
                let Some(label) = anchors
                    .into_iter()
                    .filter(|position| visible.contains(position))
                    .map(|mut position| {
                        position.x = position.x.clamp(padding, visible.size.width - padding);
                        position
                    })
                    .find(|position| {
                        let bounds = Bounds::new(*position - badge_size.center(), badge_size);
                        visible.contains(&bounds.origin)
                            && visible.contains(&bounds.bottom_right())
                            && !occupied.iter().any(|other| bounds.intersects(other))
                    })
                else {
                    continue;
                };
                occupied.push(Bounds::new(label - badge_size.center(), badge_size));
                let mut label_view = h_flex()
                    .id(("edge-label", index))
                    .when_some(call_hint, |label, hint| label.tooltip(Tooltip::text(hint)))
                    .absolute()
                    .left(label.x - px(width / 2.))
                    .top(label.y - px(10. * zoom))
                    .w(px(width))
                    .h(px(20. * zoom))
                    .justify_center()
                    .rounded_full()
                    .bg(colors.panel_background)
                    .border_1()
                    .border_color(color.opacity(0.52))
                    .text_color(color)
                    .text_size(px(12. * zoom))
                    .overflow_hidden();
                if let Some(sites) = multiple {
                    label_view = label_view
                        .occlude()
                        .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                        .child(self.call_site_menu(index, sites, caption, color, cx));
                } else {
                    label_view = label_view.child(caption.to_owned());
                }
                if multiple.is_none()
                    && let Some(site) = edge.site.clone()
                {
                    label_view = label_view.cursor_pointer().on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, _, window, cx| {
                            cx.stop_propagation();
                            this.jump(site.clone(), true, window, cx);
                        }),
                    );
                }
                labels.push(label_view);
            }
        }
        surface = surface.child(
            canvas(
                |_, _, _| (),
                move |bounds, _, window, _| {
                    paths.sort_by_key(|(_, _, highlighted, _)| *highlighted);
                    for (points, color, highlighted, uncertain) in paths {
                        paint_route(
                            window,
                            bounds.origin,
                            &points,
                            color,
                            highlighted,
                            uncertain,
                        );
                    }
                },
            )
            .absolute()
            .size_full(),
        );
        surface = surface.children(labels);
        for (index, group) in view.lambda_groups.iter().enumerate() {
            let origin = view.offset + point(px(0.), px(group.top)) * zoom;
            if origin.y + px(30. * zoom) < px(0.) || origin.y > visible.size.height {
                continue;
            }
            let owner = group.owner.clone();
            let folded = view.folded_groups.contains(&owner);
            let name = owner.rsplit("::").next().unwrap_or_default();
            let title = if name.is_empty() {
                "File-scope lambdas".to_string()
            } else {
                format!("Lambdas in {name}")
            };
            surface = surface.child(
                h_flex()
                    .id(("lambda-group", index))
                    .absolute()
                    .left(origin.x)
                    .top(origin.y)
                    .w(px(group.width * zoom))
                    .h(px(30. * zoom))
                    .gap_1()
                    .border_t_1()
                    .border_color(colors.border)
                    .text_size(px(12.5 * zoom))
                    .text_color(colors.text_muted)
                    .hover(|row| row.bg(colors.element_hover))
                    .cursor_pointer()
                    .child(
                        Icon::new(if folded {
                            IconName::ChevronRight
                        } else {
                            IconName::ChevronDown
                        })
                        .size(IconSize::Small)
                        .color(Color::Muted),
                    )
                    .child(div().flex_1().truncate().child(title))
                    .child(group.count.to_string())
                    .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                    .on_click(cx.listener(move |this, _, _, cx| {
                        cx.stop_propagation();
                        let view = &mut this.viewport;
                        if !view.folded_groups.remove(&owner) {
                            view.folded_groups.insert(owner.clone());
                        }
                        view.automatic = false;
                        view.layout(&this.graph, &this.graph, &this.preferences, cx);
                        cx.notify();
                    })),
            );
        }
        for departing in &view.motion.leaving {
            let opacity = view.motion.departing_opacity() * departing.opacity;
            if opacity <= 0. {
                continue;
            }
            let fraction = view.motion.fraction;
            let position = departing.origin + (departing.destination - departing.origin) * fraction;
            let origin = view.offset + position * zoom;
            surface = surface.child(
                h_flex()
                    .absolute()
                    .left(origin.x)
                    .top(origin.y)
                    .w(px(card_width * zoom))
                    .h(px(HEIGHT * zoom))
                    .px(px(10. * zoom))
                    .rounded_md()
                    .border_1()
                    .border_color(colors.border)
                    .bg(colors.elevated_surface_background)
                    .opacity(opacity)
                    .font_buffer(cx)
                    .text_color(colors.text)
                    .text_size(px(13. * zoom))
                    .overflow_hidden()
                    .child(div().truncate().child(departing.title.clone())),
            );
        }
        for (index, vertex) in self.graph.vertices.iter().enumerate() {
            if view.in_overview() && !view.layout.contains_key(&vertex.key) {
                continue;
            }
            let card_width = view.node_width(&vertex.key);
            let position = view.position(vertex);
            let origin = view.offset + position * zoom;
            let node_height = view.node_height(&vertex.key);
            let bounds = Bounds::new(origin, size(px(card_width * zoom), px(node_height * zoom)));
            if view.bounds.size.width > px(0.)
                && !bounds.intersects(&Bounds::new(Point::default(), view.bounds.size))
            {
                continue;
            }
            let selected = self.selected.contains(&vertex.key);
            let key = vertex.key.clone();
            let site = vertex.site.clone();
            let immediate = matches!(
                vertex.kind,
                Kind::File | Kind::Class | Kind::Namespace | Kind::Module
            );
            let workspace = self.graph_mode == Mode::Workspace;
            let open_flow = vertex.kind == Kind::Function && file_view;
            let kind = vertex.kind;
            let group = workspace && kind == Kind::Folder;
            let open = group && self.map.is_open(&site.path);
            let icon = match kind {
                Kind::Folder if open => IconName::FolderOpen,
                Kind::Folder => IconName::Folder,
                Kind::File => IconName::FileCode,
                Kind::Function => IconName::Code,
                _ => IconName::Box,
            };
            let (symbol, accent) = match vertex.kind {
                Kind::Condition => ("◇", status.warning),
                Kind::Loop => ("↻", status.modified),
                Kind::Jump | Kind::Return => ("", status.success),
                Kind::Exit => ("", colors.text_muted),
                Kind::Function => ("", colors.text),
                Kind::External => ("", status.warning),
                _ => ("", colors.text),
            };
            let pill = vertex.kind == Kind::Exit;
            let special = pill
                || matches!(
                    vertex.kind,
                    Kind::Condition | Kind::Loop | Kind::Jump | Kind::Return
                );
            let hovered = self.hover == Some(index);
            let active = selected || hovered;
            let section = self.graph.sections.get(&key);
            let expanded = self.expanded.contains(&key);
            let folded = section.filter(|_| !expanded);
            let snippet = self.graph.snippets.get(&vertex.key);
            let line = snippet
                .map(|(start, _)| {
                    if self.graph.lambda_owners.contains_key(&key) {
                        return format!("λ {start}");
                    }
                    if let Some(section) = folded
                        && section.last_line > *start
                    {
                        format!("{start}–{}", section.last_line)
                    } else {
                        start.to_string()
                    }
                })
                .unwrap_or_default();
            let preview = snippet
                .map(|(_, preview)| preview.clone())
                .unwrap_or_default();
            let code_line = preview
                .lines()
                .next()
                .unwrap_or_default()
                .trim()
                .to_string();
            let preview_runs = self.syntax.get(&preview).cloned().unwrap_or_default();
            let heading = if group {
                site.path.display().to_string()
            } else if vertex.is_symbol() {
                format!("{}\n{}:{}", vertex.title, site.path.display(), line)
            } else {
                format!(
                    "{}  ·  {line}",
                    site.path.file_name().unwrap_or_default().to_string_lossy()
                )
            };
            let signature = vertex.detail.clone();
            let outline = if active || related.contains(&index) {
                colors.text_accent
            } else if special {
                accent.opacity(0.7)
            } else {
                colors.border
            };
            let fill = colors.elevated_surface_background.blend(if active {
                colors.text_accent.opacity(0.15)
            } else if special {
                accent.opacity(0.045)
            } else {
                accent.opacity(0.)
            });
            let overview = view.in_overview();
            let font_size = if overview {
                13.5 * zoom
            } else if zoom >= 0.65 {
                (14. * zoom).max(12.)
            } else {
                14. * zoom
            };
            let name = self
                .graph
                .callback_labels
                .get(&key)
                .map_or_else(|| vertex.display_name(), String::as_str);
            let compact = view.compact.contains(&key);
            let context = view.contexts.get(&index).or_else(|| {
                folded
                    .filter(|section| !section.condition && (!compact || card_width >= 160.))
                    .map(|section| &section.summary)
            });
            let show_icon = workspace && zoom > 0.5 && (group || card_width >= 265.);
            let expandable_folder = group && self.map.children.contains_key(&site.path);
            let toggle_group = expandable_folder && zoom >= 0.55;
            let show_line = !workspace
                && !pill
                && zoom > 0.5
                && (!compact || (card_width >= 150. && folded.is_none()));
            let expand = self.graph_mode == Mode::Flow
                && (kind == Kind::Function || section.is_some())
                && zoom > 0.55;
            let pinned = self.pinned.contains(&vertex.key);
            let padding = if group || overview || (compact && folded.is_some()) {
                6.
            } else if vertex.is_return() {
                14.
            } else {
                10.
            };
            let gap = if group || overview { 4. } else { 6. };
            let mut available = (card_width - padding * 2.) * zoom - 2.;
            if show_icon {
                available -= 16. + gap * zoom;
            }
            if pinned {
                available -= 12. + 6. * zoom;
            }
            if !symbol.is_empty() {
                available -= 22. * zoom;
            }
            if show_line {
                available -= (line.len() as f32 * 7. + 6.) * zoom;
            }
            if expand || toggle_group {
                available -= 24. + gap * zoom;
            }
            let letter_width = if group { 0.55 } else { 0.61 };
            let capacity = (available / (font_size * letter_width)) as usize;
            let (first, continuation) = if kind != Kind::Exit && context.is_none() && zoom >= 0.5 {
                split_label(name, capacity)
            } else {
                (name, None)
            };
            let second = context.map(String::as_str).or(continuation);
            let font_size = if let Some(rest) = continuation {
                let longest = first
                    .trim_end()
                    .chars()
                    .count()
                    .max(rest.trim_end().chars().count()) as f32;
                (available / (longest * letter_width)).clamp(font_size * 0.90, font_size)
            } else {
                font_size
            };
            let title = if vertex.kind == Kind::Exit {
                gpui::StyledText::new("Exit")
            } else if pill && continuation.is_none() {
                gpui::StyledText::new(format!("{first}()"))
            } else if group || vertex.is_symbol() {
                gpui::StyledText::new(first.trim_end().to_owned())
            } else {
                self.styled_fragment(name, 0..first.trim_end().len(), cx)
            };
            let line_height = if second.is_some() {
                (font_size * 1.2).min((node_height - 3.) * zoom / 2.)
            } else {
                font_size * 1.3
            };
            let content = h_flex()
                .relative()
                .w_full()
                .gap(px(gap * zoom))
                .when(show_icon, |row| {
                    row.child(Icon::new(icon).size(IconSize::Small).color(Color::Accent))
                })
                .when(!symbol.is_empty(), |row| {
                    row.child(
                        div()
                            .text_color(accent)
                            .text_size(px(16. * zoom))
                            .child(symbol),
                    )
                })
                .when(show_line, |row| {
                    row.child(
                        div()
                            .font_buffer(cx)
                            .text_color(if self.graph.lambda_owners.contains_key(&key) {
                                status.info
                            } else {
                                colors.text_muted
                            })
                            .text_size(px(11. * zoom))
                            .child(line),
                    )
                })
                .child(
                    v_flex()
                        .flex_1()
                        .min_w_0()
                        .when(!group, |label| label.font_buffer(cx))
                        .text_size(px(font_size))
                        .line_height(px(line_height))
                        .text_color(accent)
                        .when(pill, |label| label.text_center())
                        .child(
                            div()
                                .w_full()
                                .truncate()
                                .text_ellipsis_middle()
                                .child(title),
                        )
                        .when_some(second, |column, text| {
                            let second_line = if context.is_some() || group || vertex.is_symbol() {
                                gpui::StyledText::new(text.to_owned())
                            } else {
                                self.styled_fragment(name, first.len()..name.len(), cx)
                            };
                            column.child(
                                div()
                                    .w_full()
                                    .truncate()
                                    .text_ellipsis_middle()
                                    .when(context.is_some(), |label| {
                                        label
                                            .text_color(colors.text_muted)
                                            .text_size(px(font_size * 0.9))
                                    })
                                    .child(second_line),
                            )
                        }),
                )
                .when(toggle_group, |row| {
                    let anchor = vertex.key.clone();
                    let path = vertex.site.path.clone();
                    row.child(
                        div()
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .child(
                                IconButton::new(
                                    ("toggle-group", index),
                                    if open {
                                        IconName::SquareMinus
                                    } else {
                                        IconName::SquarePlus
                                    },
                                )
                                .tooltip(Tooltip::text(if open { "Collapse" } else { "Expand" }))
                                .on_click(cx.listener(
                                    move |this, _, _, cx| {
                                        cx.stop_propagation();
                                        this.toggle_group(&anchor, path.clone(), !open, cx);
                                    },
                                )),
                            ),
                    )
                })
                .when(pinned, |row| {
                    row.child(Icon::new(IconName::Pin).size(IconSize::XSmall))
                })
                .when(expand, |row| {
                    let key = vertex.key.clone();
                    let tooltip = match section {
                        Some(section) if section.condition => {
                            let verb = if expanded { "Collapse" } else { "Expand" };
                            format!("{verb} {} checks", section.count)
                        }
                        Some(section) if section.count == 1 => {
                            let verb = if expanded { "Collapse" } else { "Expand" };
                            format!("{verb} initializer")
                        }
                        Some(section) if expanded => {
                            format!("Collapse {} statements", section.count)
                        }
                        Some(section) => format!("Expand {} statements", section.count),
                        None => "Toggle function body".into(),
                    };
                    row.child(
                        div()
                            .on_mouse_down(MouseButton::Left, |_, _, cx| cx.stop_propagation())
                            .child(
                                IconButton::new(
                                    ("expand-body", index),
                                    if expanded {
                                        IconName::SquareMinus
                                    } else {
                                        IconName::SquarePlus
                                    },
                                )
                                .tooltip(Tooltip::text(tooltip))
                                .on_click(cx.listener(
                                    move |this, _, _, cx| {
                                        cx.stop_propagation();
                                        this.toggle_body(&key, cx);
                                    },
                                )),
                            ),
                    )
                });
            let dimmed = self.hover.is_some() && !hovered && !related.contains(&index);
            let focus_opacity = if workspace || hovered || related.contains(&index) {
                1.
            } else {
                view.focus.opacity(index, &vertex.key)
            };
            let opacity =
                view.motion.opacity(&vertex.key) * focus_opacity * if dimmed { 0.68 } else { 1. };
            let node = v_flex()
                .id(("code-flow-vertex", index))
                .w(bounds.size.width)
                .h(bounds.size.height)
                .rounded_md()
                .when(pill || vertex.is_return(), |node| node.rounded_full())
                .border_1()
                .justify_center()
                .px(px(padding * zoom))
                .overflow_hidden()
                .border_color(outline)
                .bg(fill)
                .opacity(opacity)
                .cursor_pointer()
                .tooltip(Tooltip::element(move |_, cx| {
                    if group {
                        return div()
                            .max_w(px(480.))
                            .child(Label::new(heading.clone()).size(LabelSize::Small))
                            .into_any_element();
                    }
                    v_flex()
                        .max_w(px(480.))
                        .gap_1()
                        .child(
                            Label::new(heading.clone())
                                .size(LabelSize::Small)
                                .color(Color::Muted),
                        )
                        .child(
                            div()
                                .font_buffer(cx)
                                .text_color(cx.theme().colors().text_accent)
                                .child(signature.clone()),
                        )
                        .child(div().font_buffer(cx).text_sm().child(styled_text(
                            preview.clone(),
                            &preview_runs,
                            cx,
                        )))
                        .into_any_element()
                }));
            let node=node.on_hover(cx.listener(move |this,over:&bool,_,cx| {
                    if *over {this.hover=Some(index);} else if this.hover==Some(index){this.hover=None;}
                    cx.notify();
                }))
                .on_mouse_down(MouseButton::Left, cx.listener({
                    let key=key.clone();
                    move |this, event: &MouseDownEvent, _, cx| {
                        if !event.modifiers.shift { this.selected.clear(); }
                        if !this.selected.insert(key.clone()) { this.selected.remove(&key); }
                        if !this.preferences.pin_view && !this.pinned.contains(&key) {
                            this.viewport.drag = Some((event.position, Some(key.clone())));
                        }
                        cx.stop_propagation();
                        cx.notify();
                    }
                }))
                .on_click(cx.listener(move |this,event:&gpui::ClickEvent,window,cx|{
                    if event.modifiers().shift {return;}
                    if let gpui::ClickEvent::Mouse(mouse)=event {
                        let movement=mouse.up.position-mouse.down.position;
                        if movement.x.abs()+movement.y.abs()>px(4.) {return;}
                    }
                    if open_flow {
                        this.open_function(key.clone(),site.clone(),window,cx);
                    }else if group {
                        if expandable_folder {
                            this.toggle_group(&key,site.path.clone(),!open,cx);
                        }
                    }else if immediate || matches!(event,gpui::ClickEvent::Mouse(mouse) if mouse.down.click_count>=2) {
                        this.jump(site.clone(), true, window, cx);
                    }else{
                        this.mark(&site,cx);
                    }
                }))
                .child(content);
            let show_location = !overview
                && call_graph
                && kind == Kind::Function
                && second.is_none()
                && zoom > 0.65;
            let show_detail = !overview
                && !show_location
                && second.is_none()
                && !workspace
                && vertex.kind == Kind::Function
                && ((!pill && selected && zoom > 0.8) || zoom > 1.2);
            let node = node
                .when(show_location, |node| {
                    let detail = if file_view {
                        match (incoming[index], outgoing[index]) {
                            (0, 0) => "No links in this file".to_owned(),
                            (before, after) => format!("Incoming {before}  ·  Outgoing {after}"),
                        }
                    } else if let Some(owner) = self.graph.lambda_owners.get(&vertex.key)
                        && !owner.is_empty()
                    {
                        let parent = owner.rsplit("::").next().unwrap_or(owner);
                        format!("Lambda in {parent}")
                    } else if self.graph.root == Some(index) && !file_view {
                        let file = site_name(&vertex.site);
                        format!("Current function · {file}")
                    } else {
                        site_name(&vertex.site)
                    };
                    node.child(
                        div()
                            .text_size(px(11. * zoom))
                            .line_height(px(14. * zoom))
                            .text_color(colors.text_muted)
                            .truncate()
                            .child(detail),
                    )
                })
                .when(show_detail, |node| {
                    node.child(
                        div()
                            .font_buffer(cx)
                            .text_size(px(10. * zoom))
                            .line_height(px(13. * zoom))
                            .text_color(colors.text_muted)
                            .truncate()
                            .child(self.styled(
                                if zoom > 1.2 && !code_line.is_empty() {
                                    code_line
                                } else {
                                    vertex.detail.clone()
                                },
                                cx,
                            )),
                    )
                });
            surface = surface.child(
                div().absolute().left(origin.x).top(origin.y).child(
                    self.node_menu(index, vertex, cx)
                        .trigger(move |_, _, _| node),
                ),
            );
        }
        let focus_visible = !view.focus.members.is_empty()
            && view
                .node_bounds(Some(&view.focus.members))
                .is_some_and(|bounds| {
                    visible.contains(&(view.offset + bounds.origin * zoom))
                        && visible.contains(&(view.offset + bounds.bottom_right() * zoom))
                });
        if !view.hierarchy
            && self.preferences.minimap
            && !focus_visible
            && !self.graph.vertices.is_empty()
            && (!visible.contains(&(view.offset + graph_bounds.origin * zoom))
                || !visible.contains(&(view.offset + graph_bounds.bottom_right() * zoom)))
            && let Some((frame, scale)) = minimap_frame(visible, graph_bounds, &occupied)
        {
            surface = surface.child(self.minimap(graph_bounds, frame, scale, cx));
        }
        surface
    }
}

impl Render for CodeFlow {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        self.viewport.tick(window, cx);
        let wide = self.viewport.bounds.size.width >= window.rem_size() * 58.;
        v_flex()
            .key_context("CodeFlow")
            .track_focus(&self.focus)
            .size_full()
            .overflow_hidden()
            .bg(cx.theme().colors().panel_background)
            .child(self.toolbar(cx))
            .child(self.controls(wide, cx))
            .when(!wide && self.preferences.mode != Mode::Workspace, |panel| {
                panel.child(self.legend(false, cx))
            })
            .when(self.graph.vertices.is_empty(), |panel| {
                panel.child(
                    div().p_3().child(
                        Label::new(if !self.query_text.is_empty() {
                            "No matches"
                        } else if self.preferences.mode == Mode::Workspace {
                            "No folders"
                        } else if self.source.is_none() {
                            "Open a C/C++ file"
                        } else if self.preferences.mode == Mode::Flow && self.current.is_none() {
                            "No function selected"
                        } else {
                            "No connections"
                        })
                        .color(Color::Muted),
                    ),
                )
            })
            .when(
                self.incomplete && self.preferences.mode != Mode::Workspace,
                |panel| {
                    panel.child(div().px_2().child(
                        Label::new("Incomplete syntax · Partial results").color(Color::Warning),
                    ))
                },
            )
            .child(self.surface(cx))
    }
}

fn minimap_frame(
    visible: Bounds<Pixels>,
    graph: Bounds<Pixels>,
    occupied: &[Bounds<Pixels>],
) -> Option<(Bounds<Pixels>, f32)> {
    let scale = (100. / f32::from(graph.size.width)).min(72. / f32::from(graph.size.height));
    if !scale.is_finite() || scale <= 0. {
        return None;
    }
    // The minimap handles clicks. It must never intercept a node or its expand button.
    for scale in [scale, scale * 0.7, scale * 0.5] {
        let size = size(
            (graph.size.width * scale).max(px(12.)) + px(8.),
            (graph.size.height * scale).max(px(12.)) + px(8.),
        );
        let margin = point(px(8.), px(8.));
        let first = visible.origin + margin;
        let last = visible.bottom_right() - margin - point(size.width, size.height);
        if first.x > last.x || first.y > last.y {
            continue;
        }
        for origin in [last, point(first.x, last.y), point(last.x, first.y), first] {
            let candidate = Bounds::new(origin, size);
            if !occupied.iter().any(|bounds| bounds.intersects(&candidate)) {
                return Some((candidate, scale));
            }
        }
    }
    None
}

fn site_name(site: &analysis::Site) -> String {
    site.path
        .file_name()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned()
}

fn fork_route(
    from: Point<Pixels>,
    to: Point<Pixels>,
    width: f32,
    target_width: f32,
    yes: bool,
) -> Vec<Point<Pixels>> {
    let inset = (width - BRANCH_GAP) / 4.;
    let start = from + point(px(if yes { inset } else { width - inset }), px(HEIGHT));
    let end = to + point(px(target_width / 2.), px(0.));
    let gap = ((end.y - start.y) / 2.).min(px((ROW - HEIGHT) / 2.));
    vec![
        start,
        point(start.x, start.y + gap),
        point(start.x, end.y - gap),
        point(end.x, end.y - gap),
        end,
    ]
}

fn call_branch(
    from: Point<Pixels>,
    to: Point<Pixels>,
    width: f32,
    incoming: bool,
    offset: f32,
) -> Vec<Point<Pixels>> {
    let center = from.x + px(width / 2.);
    let gap = px((MIN_FLOW_ROW - HEIGHT) / 2.);
    if incoming {
        let side = from.x + px(width);
        let lane = side + px(24.);
        let label = from.y + px(HEIGHT) + gap;
        let end = to.y + px(HEIGHT * 0.36);
        vec![
            point(center, from.y + px(HEIGHT)),
            point(center, label),
            point(lane, label),
            point(lane, end),
            point(side, end),
        ]
    } else {
        let side = if offset < 0. {
            from.x
        } else {
            from.x + px(width)
        };
        let lane = side + px(offset);
        let start = from.y + px(HEIGHT * 0.64);
        let label = to.y - gap;
        vec![
            point(side, start),
            point(lane, start),
            point(lane, label),
            point(center, label),
            point(center, to.y),
        ]
    }
}

fn route(
    view: &Viewport,
    from: Point<Pixels>,
    to: Point<Pixels>,
    graph_bounds: Bounds<Pixels>,
    index: usize,
    label: &str,
) -> Vec<Point<Pixels>> {
    let horizontal = view.horizontal;
    let hierarchy = view.hierarchy;
    let width = view.card_width();
    if view.single_column() && from.x == to.x && (to.y - from.y > px(ROW + 1.) || to.y < from.y) {
        let left = label == "True" || (label != "False" && index.is_multiple_of(2));
        let port = if left { from.x } else { from.x + px(width) };
        let offset = if view.focus.members.is_empty() {
            20. + (index % 3) as f32 * 4.
        } else {
            12. + (index % 3) as f32 * 3.
        };
        let lane = port + px(if left { -offset } else { offset });
        let start = from.y + px(HEIGHT / 2.);
        let end = to.y + px(HEIGHT / 2.);
        return vec![
            point(port, start),
            point(lane, start),
            point(lane, end),
            point(port, end),
        ];
    }
    let (start, end, near, far, gap) = if horizontal {
        (
            point(from.y + px(HEIGHT / 2.), from.x + px(width)),
            point(to.y + px(HEIGHT / 2.), to.x),
            graph_bounds.top(),
            graph_bounds.bottom(),
            66.,
        )
    } else {
        (
            point(from.x + px(width / 2.), from.y + px(HEIGHT)),
            point(to.x + px(width / 2.), to.y),
            graph_bounds.left(),
            graph_bounds.right(),
            46.,
        )
    };
    let offset = px(13. + (index % 3) as f32 * 4.);
    let mut path = if end.y > start.y && (hierarchy || end.y - start.y <= px(gap + 2.)) {
        let mid = (start.y + end.y) / 2.;
        vec![start, point(start.x, mid), point(end.x, mid), end]
    } else {
        let side = if end.y <= start.y && start.x <= (near + far) / 2. {
            near - offset
        } else {
            far + offset
        };
        vec![
            start,
            point(start.x, start.y + offset),
            point(side, start.y + offset),
            point(side, end.y - offset),
            point(end.x, end.y - offset),
            end,
        ]
    };
    if horizontal {
        for p in &mut path {
            *p = point(p.y, p.x);
        }
    }
    path
}

fn paint_route(
    window: &mut Window,
    origin: Point<Pixels>,
    points: &[Point<Pixels>],
    color: Hsla,
    highlighted: bool,
    dashed: bool,
) {
    if points.len() < 2 {
        return;
    }
    let mut builder = PathBuilder::stroke(if highlighted { px(2.5) } else { px(1.55) });
    if dashed {
        builder = builder.dash_array(&[px(5.), px(4.)]);
    }
    builder.move_to(origin + points[0]);
    for trio in points.windows(3) {
        let incoming = trio[0] - trio[1];
        let outgoing = trio[2] - trio[1];
        let first = f32::from(incoming.x.abs() + incoming.y.abs());
        let second = f32::from(outgoing.x.abs() + outgoing.y.abs());
        let radius = 7.0_f32.min(first / 2.).min(second / 2.);
        if radius > 0. {
            builder.line_to(origin + trio[1] + incoming * (radius / first));
            builder.curve_to(
                origin + trio[1] + outgoing * (radius / second),
                origin + trio[1],
            );
        } else {
            builder.line_to(origin + trio[1]);
        }
    }
    let tip = origin + points[points.len() - 1];
    let delta = points[points.len() - 1] - points[points.len() - 2];
    let direction = delta / f32::from(delta.x.abs() + delta.y.abs()).max(1.);
    let base = tip - direction * 7.;
    let half = point(-direction.y, direction.x) * 4.;
    builder.line_to(tip - direction * 4.);
    if let Ok(path) = builder.build() {
        window.paint_path(path, color);
    }
    let mut head = PathBuilder::fill();
    head.move_to(tip);
    head.line_to(base + half);
    head.line_to(base - half);
    head.close();
    if let Ok(path) = head.build() {
        window.paint_path(path, color);
    }
}

impl CodeFlow {
    fn legend(&self, inline: bool, cx: &Context<Self>) -> impl IntoElement {
        let colors = cx.theme().colors();
        let status = cx.theme().status();
        let mut items = Vec::new();
        let file_view = self.graph_mode == Mode::File;
        let anonymous = self
            .source
            .as_ref()
            .filter(|_| file_view)
            .map_or(0, |source| {
                source
                    .functions
                    .iter()
                    .filter(|function| function.anonymous)
                    .count()
            });
        let calls = matches!(self.graph_mode, Mode::Flow | Mode::File)
            && self.graph.edges.iter().any(|edge| {
                edge.site.is_some()
                    && !edge.label.starts_with("Passed to ")
                    && edge.label != "Reference"
            });
        let inferred_calls_only = calls
            && !self
                .graph
                .edges
                .iter()
                .any(|edge| edge.site.is_some() && !edge.uncertain);
        if inferred_calls_only {
            items.push(("Calls (inferred)", status.warning, true));
        } else if calls {
            items.push(("Calls", colors.text_accent, false));
        }
        if self
            .graph
            .edges
            .iter()
            .any(|edge| edge.label.starts_with("Passed to "))
        {
            let inferred = self
                .graph
                .edges
                .iter()
                .any(|edge| edge.uncertain && edge.label.starts_with("Passed to "));
            items.push(("Function argument", status.info, inferred));
        }
        if self.graph_mode == Mode::Flow && !self.expanded.is_empty() {
            items.push(("Next", colors.text_muted, false));
            if self
                .graph
                .vertices
                .iter()
                .any(|node| matches!(node.kind, Kind::Condition | Kind::Loop))
            {
                items.push(("True / Loop", status.success, false));
                items.push(("False / Exit", status.error, true));
            }
            if self
                .graph
                .vertices
                .iter()
                .any(|node| node.kind == Kind::Loop)
            {
                items.push(("Loop back", status.modified, false));
            }
        }
        if self.graph_mode == Mode::Data {
            items.push(("Definition → Use", colors.text_accent, false));
        }
        if self.graph_mode == Mode::Dependencies {
            items.push(("Source → Dependency", colors.text_accent, false));
        }
        if self
            .graph
            .edges
            .iter()
            .any(|edge| edge.uncertain && (!inferred_calls_only || edge.site.is_none()))
        {
            items.push(("Inferred", status.warning, true));
        }
        h_flex()
            .flex_wrap()
            .gap_2()
            .px_2()
            .when(!inline && !items.is_empty(), |row| {
                row.py_1p5().border_b_1().border_color(colors.border)
            })
            .when(anonymous > 0, |row| {
                row.child(
                    Button::new("inline-lambdas", format!("Inline lambdas ({anonymous})"))
                        .label_size(LabelSize::Small)
                        .toggle_state(self.preferences.show_anonymous)
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.preferences.show_anonymous = !this.preferences.show_anonymous;
                            this.render_project(cx);
                            this.save(cx);
                            cx.notify();
                        })),
                )
            })
            .children(items.into_iter().map(|(caption, color, dashed)| {
                h_flex()
                    .gap_1()
                    .child(
                        canvas(
                            |_, _, _| (),
                            move |bounds, _, window, _| {
                                paint_route(
                                    window,
                                    bounds.origin,
                                    &[point(px(0.), px(6.)), point(px(21.), px(6.))],
                                    color,
                                    false,
                                    dashed,
                                );
                            },
                        )
                        .w(px(22.))
                        .h(px(12.)),
                    )
                    .child(
                        div()
                            .text_size(px(11.))
                            .text_color(colors.text)
                            .child(caption),
                    )
            }))
    }

    fn controls(&self, wide: bool, cx: &mut Context<Self>) -> impl IntoElement {
        let colors = cx.theme().colors();
        let calls =
            self.preferences.mode == Mode::Flow && (self.current.is_some() || self.all_functions);
        let workspace = self.preferences.mode == Mode::Workspace;
        let mut controls = h_flex()
            .flex_wrap()
            .gap_0p5()
            .px_1()
            .py_1()
            .border_b_1()
            .border_color(colors.border);
        for (id, icon, title) in [
            ("back", IconName::ArrowLeft, "Go back"),
            ("forward", IconName::ArrowRight, "Go forward"),
            ("center", IconName::Crosshair, "Center selection"),
            (
                "direction",
                IconName::ArrowRightLeft,
                "Switch layout direction",
            ),
            ("map", IconName::Minimize, "Toggle minimap"),
            ("filters", IconName::Filter, "Search and filter"),
            ("expand", IconName::ExpandVertical, "Expand all functions"),
            ("collapse", IconName::ListCollapse, "Collapse all"),
        ] {
            if workspace && id != "collapse" {
                continue;
            }
            if !calls && (id == "expand" || id == "collapse" && !workspace) {
                continue;
            }
            let active = match id {
                "filters" => self.show_filters,
                "direction" => self.preferences.horizontal,
                "map" => self.preferences.minimap,
                _ => false,
            };
            controls = controls.child(
                IconButton::new(id, icon)
                    .icon_size(IconSize::Small)
                    .tooltip(Tooltip::text(title))
                    .disabled(
                        (id == "back" && self.back.is_empty())
                            || (id == "forward" && self.forward.is_empty())
                            || (id == "center" && self.selected.is_empty())
                            || (id == "collapse" && workspace && self.graph.edges.is_empty())
                            || (id == "collapse" && calls && self.expanded.is_empty())
                            || (id == "expand"
                                && !self.graph.vertices.iter().any(|node| {
                                    node.kind == Kind::Function
                                        && !self.expanded.contains(&node.key)
                                })),
                    )
                    .toggle_state(active)
                    .on_click(cx.listener(move |this, _, window, cx| {
                        match id {
                            "back" | "forward" => this.travel(id == "forward", window, cx),
                            "center" => {
                                let view = &mut this.viewport;
                                if let Some(bounds) = view.node_bounds(Some(&this.selected)) {
                                    let before = view.camera();
                                    view.center_on(bounds);
                                    view.update_camera(this.preferences.pin_view);
                                    view.move_camera(before, cx);
                                }
                            }
                            "direction" => {
                                this.preferences.horizontal = !this.preferences.horizontal;
                                this.viewport
                                    .placed
                                    .retain(|key, _| this.pinned.contains(key));
                                this.viewport.automatic = true;
                                this.viewport.layout(
                                    &this.graph,
                                    &this.graph,
                                    &this.preferences,
                                    cx,
                                );
                            }
                            "map" => this.preferences.minimap = !this.preferences.minimap,
                            "filters" => {
                                this.show_filters = !this.show_filters;
                                if this.show_filters {
                                    this.query.focus_handle(cx).focus(window, cx);
                                } else if !this.query_text.is_empty() {
                                    this.query.update(cx, |query, cx| query.clear(window, cx));
                                }
                            }
                            "collapse" if this.preferences.mode == Mode::Workspace => {
                                this.map.collapse();
                                this.viewport.structure_focus = None;
                                this.viewport.reset();
                                this.refresh_map(cx);
                            }
                            "expand" | "collapse" => {
                                this.reset_cursor_tracking();
                                this.viewport.reset();
                                this.viewport
                                    .placed
                                    .retain(|key, _| this.pinned.contains(key));
                                this.preferences.collapse_bodies = id == "collapse";
                                this.expanded.clear();
                                if id == "expand" {
                                    this.expanded.extend(
                                        this.graph
                                            .vertices
                                            .iter()
                                            .filter(|node| node.kind == Kind::Function)
                                            .map(|node| node.key.clone()),
                                    );
                                }
                                this.render_project(cx);
                            }
                            _ => {}
                        }
                        this.save(cx);
                        cx.notify();
                    })),
            );
        }
        let controls = controls
            .when(wide && !workspace, |row| row.child(self.legend(true, cx)))
            .child(div().flex_1())
            .when(!workspace, |row| {
                row.child(
                    IconButton::new("follow", IconName::CursorIBeam)
                        .toggle_state(self.preferences.follow)
                        .tooltip(Tooltip::text("Follow cursor"))
                        .on_click(cx.listener(|this, _, _, cx| {
                            this.preferences.follow = !this.preferences.follow;
                            this.reveal_cursor = this.preferences.follow;
                            if this.preferences.follow {
                                this.attach(cx);
                            }
                            this.save(cx);
                            cx.notify();
                        })),
                )
            })
            .child(
                IconButton::new("pin", IconName::Pin)
                    .icon_size(IconSize::Small)
                    .toggle_state(self.preferences.pin_view)
                    .tooltip(Tooltip::text(if self.preferences.pin_view {
                        "Unpin zoom and position"
                    } else {
                        "Pin at 100% and scroll within the graph"
                    }))
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.preferences.pin_view = !this.preferences.pin_view;
                        if this.preferences.pin_view {
                            this.viewport
                                .placed
                                .retain(|key, _| this.pinned.contains(key));
                            this.viewport.arrange(&this.graph);
                            this.viewport.space_around_placed_nodes();
                            this.viewport.fit_to_screen(cx);
                        }
                        this.save(cx);
                        cx.notify();
                    })),
            )
            .child(
                Button::new("fit", format!("{:.0}%", self.viewport.zoom * 100.))
                    .start_icon(Icon::new(IconName::Maximize).size(IconSize::Small))
                    .label_size(LabelSize::Small)
                    .tooltip(Tooltip::text("Reset to 100% and recenter"))
                    .disabled(self.graph.vertices.is_empty())
                    .on_click(cx.listener(|this, _, _, cx| {
                        this.viewport
                            .placed
                            .retain(|key, _| this.pinned.contains(key));
                        this.viewport.arrange(&this.graph);
                        this.viewport.space_around_placed_nodes();
                        this.viewport.fit_to_screen(cx);
                        cx.notify();
                    })),
            );
        let filters = v_flex()
            .px_2()
            .gap_1()
            .py_1()
            .border_b_1()
            .border_color(colors.border)
            .child(
                div()
                    .bg(colors.editor_background)
                    .border_1()
                    .border_color(colors.border)
                    .rounded_md()
                    .px_2()
                    .py_1()
                    .child(self.query.clone()),
            )
            .when(
                (calls && (!self.all_functions || !self.expanded.is_empty()))
                    || self.preferences.mode == Mode::Dependencies,
                |row| {
                    row.child(
                        h_flex()
                            .flex_wrap()
                            .gap_1()
                            .child(
                                Label::new(format!("Depth {}", self.preferences.depth))
                                    .size(LabelSize::Small),
                            )
                            .children(
                                [
                                    ("less", "−"),
                                    ("more", "+"),
                                    ("external", "External"),
                                    ("std", "Standard library"),
                                ]
                                .into_iter()
                                .map(|(id, name)| {
                                    Button::new(id, name)
                                        .disabled(
                                            (id == "less" && self.preferences.depth == 1)
                                                || (id == "more" && self.preferences.depth == 12),
                                        )
                                        .toggle_state(match id {
                                            "external" => self.preferences.external,
                                            "std" => self.preferences.standard,
                                            _ => false,
                                        })
                                        .on_click(cx.listener(move |this, _, _, cx| {
                                            match id {
                                                "less" => {
                                                    this.preferences.depth = this
                                                        .preferences
                                                        .depth
                                                        .saturating_sub(1)
                                                        .max(1)
                                                }
                                                "more" => {
                                                    this.preferences.depth =
                                                        (this.preferences.depth + 1).min(12)
                                                }
                                                "external" => {
                                                    this.preferences.external =
                                                        !this.preferences.external
                                                }
                                                _ => {
                                                    this.preferences.standard =
                                                        !this.preferences.standard
                                                }
                                            }
                                            this.save(cx);
                                            this.render_project(cx);
                                        }))
                                }),
                            ),
                    )
                },
            );
        v_flex()
            .child(controls)
            .when(self.show_filters && !workspace, |column| {
                column.child(filters)
            })
    }
}

type Runs = Vec<(Range<usize>, language::HighlightId)>;
pub(super) type Styles = HashMap<String, Runs>;

fn styled_text(
    text: String,
    runs: &[(Range<usize>, language::HighlightId)],
    cx: &App,
) -> gpui::StyledText {
    gpui::StyledText::new(text).with_highlights(
        runs.iter()
            .filter_map(|(range, id)| Some((range.clone(), *cx.theme().syntax().get(*id)?))),
    )
}

impl CodeFlow {
    fn styled_fragment(&self, text: &str, span: Range<usize>, cx: &App) -> gpui::StyledText {
        let fragment = text.get(span.clone()).unwrap_or_default().to_owned();
        let runs = self
            .syntax
            .get(text)
            .into_iter()
            .flatten()
            .filter_map(|(range, id)| {
                let start = span.start.max(range.start);
                let end = span.end.min(range.end);
                if start >= end {
                    return None;
                }
                Some((
                    start - span.start..end - span.start,
                    *cx.theme().syntax().get(*id)?,
                ))
            });
        gpui::StyledText::new(fragment).with_highlights(runs)
    }

    fn styled(&self, text: String, cx: &App) -> gpui::StyledText {
        let runs = self
            .syntax
            .get(&text)
            .map(Vec::as_slice)
            .unwrap_or_default();
        styled_text(text, runs, cx)
    }

    pub(super) fn style_graph(&mut self, cx: &mut Context<Self>) {
        self.styling = None;
        let Some(language) = self
            .snapshot
            .as_ref()
            .and_then(|snapshot| snapshot.language().cloned())
        else {
            return;
        };
        let graph = self.graph.clone();
        self.styling = Some(cx.spawn(async move |this, cx| {
            let styles = cx
                .background_spawn(async move {
                    let mut styles = Styles::default();
                    for vertex in &graph.vertices {
                        let preview = graph
                            .snippets
                            .get(&vertex.key)
                            .map(|(_, text)| text.as_str())
                            .unwrap_or_default();
                        for code in [
                            if vertex.is_symbol() {
                                ""
                            } else {
                                vertex.title.as_str()
                            },
                            vertex.detail.as_str(),
                            preview,
                            preview.lines().next().unwrap_or_default().trim(),
                        ] {
                            if !code.is_empty() && code.len() < 1024 && !styles.contains_key(code) {
                                styles.insert(
                                    code.to_string(),
                                    language.highlight_text(code, 0..code.len()).collect(),
                                );
                            }
                        }
                    }
                    styles
                })
                .await;
            this.update(cx, |this, cx| {
                this.syntax = styles;
                cx.notify();
            })
            .log_err();
        }));
    }

    fn minimap(
        &self,
        bounds: Bounds<Pixels>,
        placement: Bounds<Pixels>,
        scale: f32,
        cx: &mut Context<Self>,
    ) -> impl IntoElement {
        let view = &self.viewport;
        let min = bounds.origin;
        let colors = cx.theme().colors();
        let accent = colors.text_accent;
        let muted = colors.text_muted;
        let positions: Vec<_> = self
            .graph
            .vertices
            .iter()
            .filter(|node| view.layout.contains_key(&node.key))
            .map(|node| {
                (
                    (view.position(node) - min) * scale,
                    view.node_width(&node.key),
                    self.selected.contains(&node.key),
                )
            })
            .collect();
        let window_origin = (-view.offset / view.zoom - min) * scale;
        let frame = size(
            view.bounds.size.width * scale / view.zoom,
            view.bounds.size.height * scale / view.zoom,
        );
        let origin = placement.origin;
        div()
            .absolute()
            .left(origin.x)
            .top(origin.y)
            .w(placement.size.width)
            .h(placement.size.height)
            .rounded_md()
            .border_1()
            .border_color(colors.border)
            .bg(colors.elevated_surface_background)
            .overflow_hidden()
            .cursor_pointer()
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(move |this, event: &MouseDownEvent, _, cx| {
                    let view = &mut this.viewport;
                    let before = view.camera();
                    let position =
                        (event.position - view.bounds.origin - origin - point(px(4.), px(4.)))
                            / scale
                            + min;
                    view.offset = point(view.bounds.size.width / 2., view.bounds.size.height / 2.)
                        - position * view.zoom;
                    view.automatic = false;
                    view.update_camera(this.preferences.pin_view);
                    view.move_camera(before, cx);
                    cx.stop_propagation();
                    cx.notify();
                }),
            )
            .child(
                canvas(
                    |_, _, _| (),
                    move |bounds, _, window, _| {
                        let base = bounds.origin + point(px(4.), px(4.));
                        for (position, card_width, selected) in positions {
                            let rect = Bounds::new(
                                base + position,
                                size(
                                    px((card_width * scale).max(2.)),
                                    px((HEIGHT * scale).max(1.)),
                                ),
                            );
                            window.paint_quad(gpui::fill(
                                rect,
                                if selected {
                                    accent
                                } else {
                                    muted.opacity(0.55)
                                },
                            ));
                        }
                        window.paint_quad(gpui::fill(
                            Bounds::new(base + window_origin, frame),
                            accent.opacity(0.22),
                        ));
                    },
                )
                .size_full(),
            )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use gpui::ScrollDelta;

    #[test]
    fn narrow_flow_separates_early_returns_and_rejoins_short_branches() {
        let (source, _) = crate::tests::parse(
            "int run(int x) { if (x < 0) return -1; if (x) x++; else x--; return x; }",
        );
        let mut graph = Graph::overview(std::path::Path::new("logic.cpp"), &source);
        graph.root = Some(0);
        graph.expand(0, &source.functions[0], &HashSet::default());
        graph.arrange();
        let node = |title: &str| {
            graph
                .vertices
                .iter()
                .find(|vertex| vertex.title == title)
                .expect("statement")
        };
        let mut view = Viewport::new();
        for width in [295., 439.] {
            view.bounds.size = size(px(width), px(800.));
            view.arrange(&graph);
            assert_eq!(view.forks.len(), 2);
            let early = node("return -1;");
            let yes = node("x++;");
            let no = node("x--;");
            assert!(view.node_width(&early.key) < view.card_width() / 2.);
            assert_eq!(view.position(yes).y, view.position(no).y);
            assert!(view.position(yes).x + px(view.node_width(&yes.key)) < view.position(no).x);
            assert!(view.position(node("return x;")).y > view.position(no).y);
            let bypass = fork_route(
                view.position(node("if (x < 0)")),
                view.position(node("if (x)")),
                view.card_width(),
                view.card_width(),
                false,
            );
            assert!(bypass[1].x > view.position(early).x + px(view.node_width(&early.key)));
        }
        view.horizontal = true;
        view.arrange(&graph);
        assert!(view.forks.is_empty() && view.compact.is_empty());
    }

    #[test]
    fn narrow_flow_keeps_nested_paths_together_until_the_join() {
        let (source, _) = crate::tests::parse(
            "int run(int x) {
                if (x) {
                    if (ready()) read();
                    process();
                } else {
                    if (waiting()) retry();
                    finish();
                }
                return x;
            }",
        );
        let mut graph = Graph::overview(std::path::Path::new("paths.cpp"), &source);
        graph.root = Some(0);
        graph.expand(0, &source.functions[0], &HashSet::default());
        graph.arrange();
        let mut view = Viewport::new();
        view.bounds.size = size(px(439.), px(700.));
        view.arrange(&graph);
        let position = |title: &str| {
            let vertex = graph
                .vertices
                .iter()
                .find(|vertex| vertex.title == title)
                .expect("step");
            view.position(vertex).y
        };
        assert_eq!(view.layout.len(), graph.vertices.len());
        assert!(position("read();") < position("process();"));
        assert!(position("process();") < position("if (waiting())"));
        assert!(position("retry();") < position("finish();"));
        assert!(position("finish();") < position("return x;"));
    }

    #[test]
    fn name_wrapping_preserves_words_and_unicode() {
        assert_eq!(split_label("ReadValue", 12), ("ReadValue", None));
        assert_eq!(
            split_label("ReadValueFromCache", 11),
            ("ReadValue", Some("FromCache"))
        );
        assert_eq!(split_label("read_센서값", 5), ("read_", Some("센서값")));
        assert_eq!(
            split_label("if (!raw || !rec || rec->GetEntries() <= 0.0)", 23),
            ("if (!raw || !rec || ", Some("rec->GetEntries() <= 0.0)"))
        );
        assert_eq!(
            split_label("ReadFileMetadataData()", 12),
            ("ReadFile", Some("MetadataData()"))
        );
        for capacity in 0..30 {
            let name = "computeΔΜεταβολήFromInput";
            let (first, second) = split_label(name, capacity);
            assert_eq!(format!("{first}{}", second.unwrap_or_default()), name);
        }
    }

    #[test]
    fn collapsing_folders_keeps_the_pin_and_spaces_only_overlapping_nodes() {
        const COLUMN: f32 = WIDTH + FOLDER_GAP;
        let mut view = Viewport::new();
        let pinned = point(px(COLUMN), px(38.));
        view.placed.insert("analysis".into(), pinned);
        for (key, x, y) in [
            ("root", 0., 114.),
            ("analysis", COLUMN, 0.),
            ("app", COLUMN, 76.),
            ("include", COLUMN, 152.),
        ] {
            view.layout.insert(key.into(), point(px(x), px(y)));
        }
        view.space_around_placed_nodes();
        assert_eq!(view.layout.get("analysis"), Some(&pinned));
        assert!(
            view.layout
                .get("app")
                .is_some_and(|node| node.y > pinned.y + px(HEIGHT))
        );
        assert_eq!(
            view.layout.get("include"),
            Some(&point(px(COLUMN), px(152.)))
        );
        assert_eq!(view.layout.get("root"), Some(&point(px(0.), px(114.))));
    }

    #[test]
    fn nested_focus_keeps_only_the_body_and_direct_neighbors_bright() {
        let (source, _) = crate::tests::parse("void read(){} void other(){} void run(){read();}");
        let path = PathBuf::from("pkg/src/parser.cpp");
        let mut graph = Graph::overview(&path, &source);
        graph.expand(2, &source.functions[2], &HashSet::default());
        graph.connect(3, 0, "Callee", None, false);
        let mut view = Viewport::new();
        view.bounds = Bounds::new(Point::default(), size(px(440.), px(860.)));
        view.arrange(&graph);
        view.fit(false);
        assert!(view.single_column());
        assert!(view.card_width() > 300.);
        let folder = || ExpansionTarget::Path(PathBuf::from("pkg/src"));
        let body = || ExpansionTarget::Function(graph.vertices[2].key.clone());
        let original = view.camera();
        view.toggle_focus(folder(), true);
        view.focus.update(&graph);
        view.fit(false);
        view.offset.y -= px(74.);
        view.automatic = false;
        let previous = view.camera();
        view.toggle_focus(body(), true);
        view.focus.update(&graph);
        view.fit(false);
        assert!(view.zoom > original.zoom);
        assert_eq!(view.focus.opacity(2, &graph.vertices[2].key), 1.);
        assert_eq!(view.focus.opacity(3, &graph.vertices[3].key), 1.);
        let neighbor = view.focus.opacity(0, &graph.vertices[0].key);
        assert!(neighbor > 0.2 && neighbor < 1.);
        assert!(view.focus.opacity(1, &graph.vertices[1].key) < 0.2);
        view.toggle_focus(body(), false);
        view.focus.update(&graph);
        assert!(view.destination() == previous);
        assert_eq!(view.focus.members.len(), graph.vertices.len());
        view.toggle_focus(folder(), false);
        view.focus.update(&graph);
        assert!(view.destination() == original);
        assert!(view.focus.members.is_empty());
    }

    #[test]
    fn minimap_leaves_the_selected_node_clickable_in_a_small_dock() {
        let visible = Bounds::new(Point::default(), size(px(428.), px(377.)));
        let graph = Bounds::new(Point::default(), size(px(1350.), px(2100.)));
        let card = Bounds::new(point(px(232.), px(320.)), size(px(182.), px(43.)));
        let (frame, _) = minimap_frame(visible, graph, &[card]).expect("free corner");
        assert!(!frame.intersects(&card));
        assert!(visible.contains(&frame.origin));
        assert!(visible.contains(&frame.bottom_right()));
        assert!(minimap_frame(visible, graph, &[visible]).is_none());
    }

    #[test]
    fn tall_workspace_structure_opens_with_the_root_in_view() {
        let mut view = Viewport::new();
        view.hierarchy = true;
        view.bounds = Bounds::new(Point::default(), size(px(420.), px(760.)));
        let root = point(px(0.), px(2500.));
        view.layout.insert("project".into(), root);
        view.layout.insert("first".into(), point(px(1600.), px(0.)));
        view.layout
            .insert("last".into(), point(px(1600.), px(5000.)));
        view.fit(false);
        let visible = view.offset + root * view.zoom;
        assert!(view.bounds.contains(&visible));
        assert!(
            view.bounds
                .contains(&(visible + point(px(WIDTH), px(HEIGHT)) * view.zoom))
        );
    }

    #[test]
    fn fit_and_center_use_the_full_area_of_the_requested_nodes() -> anyhow::Result<()> {
        let mut view = Viewport::new();
        view.bounds = Bounds::new(point(px(700.), px(110.)), size(px(620.), px(700.)));
        view.layout.insert("root".into(), point(px(100.), px(200.)));
        view.layout.insert("left".into(), point(px(320.), px(100.)));
        view.layout
            .insert("right".into(), point(px(320.), px(300.)));
        view.placed
            .insert("right".into(), point(px(320.), px(340.)));
        view.fit(true);
        let center = view.bounds.size.center();
        assert_eq!(
            view.offset + point(px(210. + view.card_width() / 2.), px(242.)) * view.zoom,
            center
        );

        let zoom = view.zoom;
        let selection = HashSet::from_iter(["left".to_owned(), "right".to_owned()]);
        let bounds = view
            .node_bounds(Some(&selection))
            .ok_or_else(|| anyhow::anyhow!("missing selection bounds"))?;
        view.center_on(bounds);
        assert_eq!(
            view.offset + point(px(320. + view.card_width() / 2.), px(242.)) * zoom,
            center
        );
        assert_eq!(view.zoom, zoom);
        Ok(())
    }

    #[test]
    fn pin_never_shrinks_a_long_flow_and_limits_scroll_to_overflow() {
        let mut view = Viewport::new();
        view.bounds = Bounds::new(point(px(712.), px(101.)), size(px(440.), px(920.)));
        for index in 0..200 {
            view.layout.insert(
                format!("node-{index}"),
                point(px(0.), px(index as f32 * ROW)),
            );
        }
        view.root = Some("node-0".into());
        view.fit(true);
        let first = view.offset;
        assert_eq!(view.zoom, 1.);
        assert_eq!(first.y, px(26.));
        let scroll = |x, y| ScrollEvent {
            delta: ScrollDelta::Pixels(point(px(x), px(y))),
            ..Default::default()
        };
        view.scroll_pinned(&scroll(200., -220.));
        assert_eq!(view.offset, first - point(px(0.), px(220.)));
        view.bounds.size.width = px(296.);
        view.update_camera(true);
        assert_eq!(view.offset.y, first.y - px(220.));
        assert_eq!(view.zoom, 1.);
        let graph = view.node_bounds(None).expect("flow");
        view.scroll_pinned(&scroll(-90., -100000.));
        assert_eq!(
            view.offset.y + graph.bottom(),
            view.bounds.size.height - px(26.)
        );
        assert_eq!(
            view.offset.x + graph.center().x,
            view.bounds.size.center().x
        );
        view.scroll_pinned(&scroll(0., 100000.));
        assert_eq!(view.offset.y, first.y);
        view.magnify(view.bounds.center(), 1.5);
        view.update_camera(true);
        assert_eq!(view.zoom, 1.);
        assert_eq!(view.offset.y, first.y);
    }

    #[test]
    fn pinned_workspace_scrolls_sideways_and_keeps_short_rows_centered() {
        let mut view = Viewport::new();
        view.horizontal = true;
        view.hierarchy = true;
        view.bounds = Bounds::new(Point::default(), size(px(390.), px(700.)));
        view.layout
            .insert("project".into(), point(px(-1300.), px(-570.)));
        view.layout
            .insert("method".into(), point(px(-360.), px(-510.)));
        view.root = Some("project".into());
        view.fit(true);
        let bounds = view.node_bounds(None).expect("workspace");
        assert_eq!(view.offset.x + bounds.left(), px(14.));
        view.scroll_pinned(&ScrollEvent {
            delta: ScrollDelta::Pixels(point(px(-5000.), px(200.))),
            ..Default::default()
        });
        assert_eq!(
            view.offset.x + bounds.right(),
            view.bounds.size.width - px(14.)
        );
        assert_eq!(
            view.offset.y + bounds.center().y,
            view.bounds.size.center().y
        );
        assert_eq!(view.zoom, 1.);
        view.bounds.size.width = px(1500.);
        view.update_camera(true);
        let bounds = view.node_bounds(None).expect("resized workspace");
        assert_eq!(view.offset + bounds.center(), view.bounds.size.center());
        let last = point(px(-360.), px(-510.));
        let first = point(px(-1300.), px(-570.));
        assert!(
            route(&view, last, first, bounds, 0, "Call")
                .iter()
                .all(|point| view.bounds.contains(&(view.offset + *point)))
        );
    }

    #[test]
    fn trackpad_scrolling_pans_without_zooming_and_pinch_preserves_focus() {
        let mut view = Viewport::new();
        let position = point(px(160.), px(95.));
        let original = view.offset;
        let zoom = view.zoom;
        for delta in [point(px(-32.), px(0.)), point(px(12.), px(-8.))] {
            view.scroll(&ScrollEvent {
                position,
                delta: ScrollDelta::Pixels(delta),
                ..Default::default()
            });
        }
        assert_eq!(view.offset, original + point(px(-20.), px(-8.)));
        assert_eq!(view.zoom, zoom);

        let focus = (position - view.offset) / view.zoom;
        view.magnify(position, 1.25);
        assert!(view.zoom > zoom);
        assert_eq!((position - view.offset) / view.zoom, focus);
        view.magnify(position, 0.8);
        assert_eq!(view.zoom, zoom);

        view.scroll(&ScrollEvent {
            position,
            delta: ScrollDelta::Lines(point(0., 1.)),
            ..Default::default()
        });
        assert!(view.zoom > zoom);
    }
}
