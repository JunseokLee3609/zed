use crate::analysis::{
    Edge, Function, Graph, Kind, Site, Vertex, children, code, declarator, field,
};
use collections::{HashMap, HashSet};
use std::{ops::Range, path::Path};
use tree_sitter::Node;

#[derive(Debug)]
pub struct Block {
    pub span: Range<usize>,
    pub title: String,
    pub kind: Kind,
    occurrence: usize,
    operation: Option<Operation>,
}

impl Block {
    fn key(&self, parent: &str) -> String {
        format!("{parent}:{}:{}", self.title, self.occurrence)
    }
}

#[derive(Debug)]
struct Operation {
    target: Option<String>,
    call: Option<String>,
    initializer_count: Option<usize>,
}

impl Operation {
    fn from_node(node: Node<'_>, text: &str) -> Self {
        let target = if node.kind() == "declaration" {
            field(node, "declarator").map(declarator)
        } else {
            children(node)
                .next()
                .and_then(|expression| match expression.kind() {
                    "assignment_expression" => field(expression, "left"),
                    "update_expression" => field(expression, "argument"),
                    "binary_expression" => {
                        let mut left = expression;
                        while field(left, "operator").is_some_and(|op| code(op, text) == "<<") {
                            left = field(left, "left")?;
                        }
                        (left != expression).then_some(left)
                    }
                    _ => None,
                })
        };
        let initializer_count = if node.kind() == "declaration"
            && node.end_byte() - node.start_byte() > 48
            && let Some(binding) = field(node, "declarator")
            && let Some(value) = field(binding, "value")
            && value.kind() == "initializer_list"
            && node
                .children_by_field_name("declarator", &mut node.walk())
                .count()
                == 1
        {
            let mut values = value;
            while values.named_child_count() == 1
                && let Some(inner) = values.named_child(0)
                && inner.kind() == "initializer_list"
            {
                values = inner;
            }
            Some(children(values).count()).filter(|count| *count > 1)
        } else {
            None
        };
        Self {
            target: target.map(|name| code(name, text).to_owned()),
            call: Self::outer_call(node, text).map(str::to_owned),
            initializer_count,
        }
    }

    fn outer_call<'a>(node: Node<'_>, text: &'a str) -> Option<&'a str> {
        match node.kind() {
            "lambda_expression" | "function_definition" => return None,
            "call_expression" => {
                let callee = field(node, "function")?;
                let name = field(callee, "name").unwrap_or(callee);
                // The C++ grammar represents named casts as template calls.
                if !matches!(
                    code(name, text),
                    "dynamic_cast" | "static_cast" | "const_cast" | "reinterpret_cast"
                ) {
                    return Some(code(callee, text));
                }
            }
            _ => {}
        }
        children(node).find_map(|child| Self::outer_call(child, text))
    }
}

pub struct Section {
    pub count: usize,
    pub condition: bool,
    pub summary: String,
    pub last_line: usize,
    pub search: String,
}

#[derive(Debug)]
struct Check {
    span: Range<usize>,
    title: String,
    on_true: Option<usize>,
    on_false: Option<usize>,
}

impl Check {
    fn collect(
        mut node: Node<'_>,
        text: &str,
        base: usize,
        checks: &mut Vec<Self>,
        on_true: Option<usize>,
        on_false: Option<usize>,
    ) -> usize {
        while matches!(node.kind(), "condition_clause" | "parenthesized_expression")
            && node.named_child_count() == 1
            && let Some(inner) = node.named_child(0)
        {
            node = inner;
        }
        if node.kind() == "binary_expression"
            && let Some(operator) = field(node, "operator")
            && matches!(operator.kind(), "&&" | "||")
            && let (Some(left), Some(right)) = (field(node, "left"), field(node, "right"))
        {
            // For a || b only the false path reaches b. For a && b it is the true path.
            let next = Some(Self::collect(right, text, base, checks, on_true, on_false));
            let (yes, no) = if operator.kind() == "||" {
                (on_true, next)
            } else {
                (next, on_false)
            };
            return Self::collect(left, text, base, checks, yes, no);
        }
        let id = checks.len();
        checks.push(Self {
            span: node.start_byte() - base..node.end_byte() - base,
            title: code(node, text)
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" "),
            on_true,
            on_false,
        });
        id
    }
}

#[derive(Debug)]
struct Run {
    members: Vec<usize>,
    title: String,
    summary: String,
}

#[derive(Default, Debug)]
pub struct Flow {
    pub blocks: Vec<Block>,
    pub links: Vec<(usize, usize, String)>,
    pub entry: usize,
    loop_parts: HashMap<usize, usize>,
    checks: collections::BTreeMap<usize, Vec<Check>>,
    runs: Vec<Run>,
    sections: Vec<(Range<usize>, usize)>,
}

#[derive(Clone, Copy, Default)]
struct Targets {
    stop: usize,
    again: usize,
    handler: Option<usize>,
}

struct Builder<'a> {
    text: &'a str,
    base: usize,
    flow: Flow,
    labels: HashMap<String, usize>,
    jumps: Vec<(usize, String)>,
}

impl Flow {
    pub fn build(function: Node<'_>, body: Node<'_>, text: &str) -> Self {
        let mut builder = Builder {
            text,
            base: function.start_byte(),
            flow: Flow::default(),
            labels: HashMap::default(),
            jumps: Vec::new(),
        };
        builder.block(
            body.end_byte().saturating_sub(1).max(function.start_byte())..body.end_byte(),
            Kind::Exit,
            "Exit",
        );
        builder.flow.entry = builder.statement(body, 0, Targets::default());
        for (jump, label) in builder.jumps {
            if let Some(&destination) = builder.labels.get(&label) {
                builder.flow.links.push((jump, destination, "goto".into()));
            }
        }
        builder.flow.collect_runs();
        builder.flow.index_sections();
        builder.flow
    }

    fn index_sections(&mut self) {
        let mut counts = HashMap::default();
        for block in &mut self.blocks {
            let count = counts.entry(block.title.as_str()).or_insert(0);
            block.occurrence = *count;
            *count += 1;
        }
        for run in &self.runs {
            if let (Some(&first), Some(&last)) = (run.members.first(), run.members.last()) {
                self.sections.push((
                    self.blocks[first].span.start..self.blocks[last].span.end,
                    first,
                ));
            }
        }
        for (&id, checks) in &self.checks {
            self.sections
                .extend(checks.iter().map(|check| (check.span.clone(), id)));
        }
        self.sections.sort_unstable_by_key(|(span, _)| span.start);
    }

    pub fn section_at(&self, parent: &str, offset: usize) -> Option<String> {
        let end = self
            .sections
            .partition_point(|(span, _)| span.start <= offset);
        let (span, id) = self.sections.get(end.checked_sub(1)?)?;
        span.contains(&offset).then(|| self.blocks[*id].key(parent))
    }

    fn collect_runs(&mut self) {
        // A single incoming and outgoing path is required even when a second
        // edge (e.g. an exception) is hidden in the current view.
        let mut incoming = vec![0; self.blocks.len()];
        let mut outgoing = vec![0; self.blocks.len()];
        incoming[self.entry] += 1;
        for &(from, to, _) in &self.links {
            outgoing[from] += 1;
            incoming[to] += 1;
        }
        let mut next = vec![None; self.blocks.len()];
        let mut continued = vec![false; self.blocks.len()];
        for (from, to, label) in &self.links {
            let (from, to) = (*from, *to);
            if outgoing[from] == 1
                && incoming[to] == 1
                && label.is_empty()
                && self.blocks[from].operation.is_some()
                && (self.blocks[to].operation.is_some() || self.blocks[to].kind == Kind::Return)
                && !self.checks.contains_key(&to)
                && !self.loop_parts.contains_key(&from)
                && !self.loop_parts.contains_key(&to)
                && self.blocks[from].span.end <= self.blocks[to].span.start
            {
                next[from] = Some(to);
                continued[to] = true;
            }
        }
        for (first, &continues) in continued.iter().enumerate() {
            if continues {
                continue;
            }
            if next[first].is_none() {
                if let Some(Operation {
                    target: Some(target),
                    call: None,
                    initializer_count: Some(count),
                }) = &self.blocks[first].operation
                {
                    self.runs.push(Run {
                        members: vec![first],
                        title: format!("{target} = {{…}}"),
                        summary: format!("{count} initializers"),
                    });
                }
                continue;
            }
            let mut members = vec![first];
            let mut current = first;
            while let Some(step) = next[current] {
                members.push(step);
                current = step;
            }
            let (title, summary) = if self.blocks[current].kind == Kind::Return {
                let (work, _) = self.describe_run(&members[..members.len() - 1]);
                (self.blocks[current].title.clone(), work)
            } else {
                self.describe_run(&members)
            };
            self.runs.push(Run {
                members,
                title,
                summary,
            });
        }
    }

    fn describe_run(&self, members: &[usize]) -> (String, String) {
        let mut calls = Vec::new();
        let mut targets = Vec::new();
        for operation in members
            .iter()
            .filter_map(|&id| self.blocks[id].operation.as_ref())
        {
            if let Some(name) = operation.target.as_deref() {
                targets.push(name);
            }
            if let Some(name) = operation.call.as_deref() {
                if let Some((last, count)) = calls.last_mut()
                    && *last == name
                {
                    *count += 1;
                } else {
                    calls.push((name, 1usize));
                }
            }
        }
        let statements = if members.len() == 1 {
            self.blocks[members[0]].title.clone()
        } else {
            format!("{} statements", members.len())
        };
        let targets = targets.join(", ");
        if calls.is_empty() {
            return if targets.is_empty() {
                (statements, self.blocks[members[0]].title.clone())
            } else {
                (targets, statements)
            };
        }
        let title = calls
            .into_iter()
            .map(|(name, count)| {
                if count == 1 {
                    format!("{name}()")
                } else {
                    format!("{name}() ×{count}")
                }
            })
            .collect::<Vec<_>>()
            .join(" · ");
        (
            title,
            if targets.is_empty() {
                statements
            } else {
                targets
            },
        )
    }
}

impl Builder<'_> {
    fn condition(&mut self, id: usize, expression: Node<'_>) {
        let mut checks = Vec::new();
        Check::collect(expression, self.text, self.base, &mut checks, None, None);
        if checks.len() > 1 {
            self.flow.checks.insert(id, checks);
        }
    }

    fn block(&mut self, span: Range<usize>, kind: Kind, title: &str) -> usize {
        let id = self.flow.blocks.len();
        self.flow.blocks.push(Block {
            span: span.start.saturating_sub(self.base)..span.end.saturating_sub(self.base),
            title: title.split_whitespace().collect::<Vec<_>>().join(" "),
            kind,
            occurrence: 0,
            operation: None,
        });
        id
    }

    fn link(&mut self, from: usize, to: usize, label: &str) {
        self.flow.links.push((from, to, label.into()));
    }

    fn sequence<'a>(
        &mut self,
        statements: impl Iterator<Item = Node<'a>>,
        next: usize,
        targets: Targets,
    ) -> usize {
        let statements: Vec<_> = statements.collect();
        statements
            .into_iter()
            .rev()
            .fold(next, |next, node| self.statement(node, next, targets))
    }

    fn statement(&mut self, node: Node<'_>, next: usize, targets: Targets) -> usize {
        let text = self.text;
        let start = node.start_byte();
        let condition = field(node, "condition");
        let body = field(node, "body");
        match node.kind() {
            "compound_statement" | "else_clause" | "declaration_list" => {
                self.sequence(children(node), next, targets)
            }
            "if_statement" => {
                let test = condition.unwrap_or(node);
                let branch = self.block(
                    start..test.end_byte(),
                    Kind::Condition,
                    &format!("if {}", code(test, text)),
                );
                self.condition(branch, test);
                let yes = field(node, "consequence")
                    .map_or(next, |child| self.statement(child, next, targets));
                let no = field(node, "alternative")
                    .map_or(next, |child| self.statement(child, next, targets));
                self.link(branch, yes, "True");
                self.link(branch, no, "False");
                branch
            }
            "for_statement" | "for_range_loop" | "while_statement" | "do_statement" => {
                let is_do = node.kind() == "do_statement";
                let range_loop = node.kind() == "for_range_loop";
                let test = condition.or_else(|| field(node, "right"));
                let span = if is_do {
                    test.map(|value| value.byte_range())
                        .unwrap_or_else(|| node.byte_range())
                } else {
                    start..body.map_or(node.end_byte(), |statement| statement.start_byte())
                };
                let title = if range_loop {
                    text.get(span.clone()).unwrap_or("for").to_string()
                } else {
                    let keyword = if node.kind() == "for_statement" {
                        "for"
                    } else {
                        "while"
                    };
                    format!(
                        "{keyword} {}",
                        test.map_or("true", |value| code(value, text))
                    )
                };
                let branch = self.block(span, Kind::Loop, &title);
                let again = if let Some(step) = field(node, "update") {
                    self.loop_part(step, branch, targets)
                } else {
                    branch
                };
                let loop_targets = Targets {
                    stop: next,
                    again,
                    ..targets
                };
                let first = body.map_or(again, |body| self.statement(body, again, loop_targets));
                self.link(branch, first, "True");
                if test.is_some() {
                    self.link(branch, next, "False");
                }
                if is_do {
                    first
                } else {
                    field(node, "initializer")
                        .map_or(branch, |init| self.loop_part(init, branch, targets))
                }
            }
            "switch_statement" => {
                let test = condition.unwrap_or(node);
                let branch = self.block(
                    start..test.end_byte(),
                    Kind::Condition,
                    &format!("switch {}", code(test, text)),
                );
                let mut fallthrough = next;
                let mut has_default = false;
                if let Some(body) = body {
                    let cases: Vec<_> = children(body)
                        .filter(|case| case.kind() == "case_statement")
                        .collect();
                    for case in cases.into_iter().rev() {
                        let value = field(case, "value");
                        let label = value.map_or("default", |value| code(value, text));
                        has_default |= value.is_none();
                        let entry = self.sequence(
                            children(case).filter(|child| Some(*child) != value),
                            fallthrough,
                            Targets {
                                stop: next,
                                ..targets
                            },
                        );
                        let end = value
                            .map_or(case.start_byte() + 7, |value| value.end_byte())
                            .min(case.end_byte());
                        fallthrough = self.block(case.start_byte()..end, Kind::Statement, label);
                        self.link(fallthrough, entry, "");
                        self.link(branch, fallthrough, label);
                    }
                }
                if !has_default {
                    self.link(branch, next, "Other");
                }
                branch
            }
            "labeled_statement" => {
                let label = field(node, "label");
                let name = label.map_or("", |id| code(id, text));
                let id = self.block(start..start + name.len(), Kind::Statement, name);
                self.labels.insert(name.to_owned(), id);
                let entry = self.sequence(
                    children(node).filter(|child| Some(*child) != label),
                    next,
                    targets,
                );
                self.link(id, entry, "");
                id
            }
            "goto_statement" => {
                let jump = self.block(node.byte_range(), Kind::Jump, code(node, text));
                if let Some(label) = field(node, "label") {
                    self.jumps.push((jump, code(label, text).to_owned()));
                }
                jump
            }
            "try_statement" => {
                let dispatch = self.block(start..start + 3, Kind::Condition, "Exception");
                let mut exhaustive = false;
                for catch in children(node).filter(|child| child.kind() == "catch_clause") {
                    let parameters =
                        field(catch, "parameters").map_or("", |params| code(params, text));
                    exhaustive |= parameters.contains("...");
                    let entry = field(catch, "body")
                        .map_or(next, |body| self.statement(body, next, targets));
                    self.link(dispatch, entry, &format!("catch {parameters}"));
                }
                if !exhaustive {
                    self.link(dispatch, targets.handler.unwrap_or(0), "Rethrow");
                }
                body.map_or(next, |body| {
                    self.statement(
                        body,
                        next,
                        Targets {
                            handler: Some(dispatch),
                            ..targets
                        },
                    )
                })
            }
            _ => {
                let call = has_call(node);
                let (kind, destination) = match node.kind() {
                    "break_statement" => (Kind::Jump, targets.stop),
                    "continue_statement" => (Kind::Jump, targets.again),
                    "return_statement" | "co_return_statement" => (Kind::Return, 0),
                    "throw_statement" => (Kind::Jump, targets.handler.unwrap_or(0)),
                    _ if call => (Kind::Call, next),
                    _ => (Kind::Statement, next),
                };
                let id = self.block(node.byte_range(), kind, code(node, text));
                if kind == Kind::Return
                    && targets.handler.is_none()
                    && let Some(expression) = children(node).next()
                {
                    self.condition(id, expression);
                }
                if node.kind() == "declaration"
                    && let Some(binding) = field(node, "declarator")
                    && field(binding, "value")
                        .is_some_and(|value| value.kind() == "lambda_expression")
                {
                    let name = declarator(binding);
                    self.flow.blocks[id].title = format!("λ {}", code(name, text));
                } else if matches!(node.kind(), "declaration" | "expression_statement") {
                    self.flow.blocks[id].operation = Some(Operation::from_node(node, text));
                }
                self.link(id, destination, "");
                if call && let Some(handler) = targets.handler {
                    self.link(id, handler, "Throws?");
                }
                id
            }
        }
    }

    fn loop_part(&mut self, node: Node<'_>, header: usize, targets: Targets) -> usize {
        let part = self.statement(node, header, targets);
        // The original initializer and update are still needed by data-flow analysis.
        if targets.handler.is_none()
            && matches!(self.flow.blocks[part].kind, Kind::Statement | Kind::Call)
        {
            self.flow.loop_parts.insert(part, header);
        }
        part
    }
}

fn has_call(node: Node<'_>) -> bool {
    node.kind() == "call_expression"
        || (node.kind() != "lambda_expression" && children(node).any(has_call))
}

impl Graph {
    pub fn add_function(&mut self, path: &Path, function: &Function) -> usize {
        let id = self.vertices.len();
        let vertex = Vertex::function(path, function, 0);
        if function.lambda {
            let owner = function.name.rsplit_once("::").map_or("", |(name, _)| name);
            self.lambda_owners
                .insert(vertex.key.clone(), owner.to_owned());
        }
        if let Some(argument) = &function.callback_label {
            self.callback_labels
                .insert(vertex.key.clone(), argument.clone());
        }
        self.vertices.push(vertex);
        id
    }

    pub fn connect(
        &mut self,
        from: usize,
        to: usize,
        label: &str,
        site: Option<Site>,
        uncertain: bool,
    ) {
        self.edges.push(Edge {
            from,
            to,
            label: label.into(),
            site,
            line: None,
            column: None,
            uncertain,
        });
    }

    pub fn expand(&mut self, root: usize, function: &Function, expanded: &HashSet<String>) {
        let flow = &function.body;
        if flow.blocks.is_empty() {
            return;
        }
        let Some(parent) = self.vertices.get(root).cloned() else {
            return;
        };
        let mut nodes = Vec::with_capacity(flow.blocks.len());
        for block in &flow.blocks {
            let span = function.span.start + block.span.start..function.span.start + block.span.end;
            nodes.push(Vertex {
                key: block.key(&parent.key),
                title: block.title.clone(),
                detail: function.name.clone(),
                kind: block.kind,
                site: Site {
                    path: parent.site.path.clone(),
                    span,
                },
                rank: 0,
            });
        }
        let mut owner: Vec<_> = (0..nodes.len()).collect();
        for (&part, &header) in &flow.loop_parts {
            owner[part] = header;
        }
        for run in &flow.runs {
            let Some((&first, rest)) = run.members.split_first() else {
                continue;
            };
            let node = &mut nodes[first];
            let collapsed = !expanded.contains(&node.key);
            if collapsed {
                node.title.clone_from(&run.title);
                for &step in rest {
                    owner[step] = first;
                    node.site.span.end = function.span.start + flow.blocks[step].span.end;
                    if flow.blocks[step].kind == Kind::Return {
                        node.kind = Kind::Return;
                    }
                }
            }
            self.sections.insert(
                node.key.clone(),
                Section {
                    count: run.members.len(),
                    condition: false,
                    summary: run.summary.clone(),
                    last_line: 0,
                    search: String::new(),
                },
            );
        }
        let mut display = vec![0; nodes.len()];
        for (id, node) in nodes.into_iter().enumerate() {
            if owner[id] == id {
                display[id] = self.vertices.len();
                self.vertices.push(node);
            }
        }
        self.connect(root, display[owner[flow.entry]], "", None, false);
        let mut outcomes = HashMap::<usize, [Option<usize>; 2]>::default();
        for &(from, to, ref label) in &flow.links {
            let source = display[owner[from]];
            let target = display[owner[to]];
            if flow.checks.contains_key(&from) && expanded.contains(&self.vertices[source].key) {
                let branch = outcomes.entry(from).or_default();
                branch[usize::from(label == "False")] = Some(target);
                continue;
            }
            if source == target && from != to && label.is_empty() {
                continue;
            }
            self.connect(source, target, label, None, label.ends_with('?'));
        }
        for (&id, checks) in &flow.checks {
            let first = display[id];
            let parent = self.vertices[first].clone();
            self.sections.insert(
                parent.key.clone(),
                Section {
                    count: checks.len(),
                    condition: true,
                    summary: String::new(),
                    last_line: 0,
                    search: String::new(),
                },
            );
            let Some(branches) = outcomes.get(&id) else {
                continue;
            };
            let (yes, no) = if parent.kind == Kind::Return {
                let mut result = parent.clone();
                result.key.push_str(":result");
                result.title = if parent.title.starts_with("co_return") {
                    "co_return"
                } else {
                    "return"
                }
                .to_owned();
                result.site.span.end = result.site.span.start + result.title.len();
                let destination = self.vertices.len();
                self.vertices.push(result);
                (destination, destination)
            } else if let [Some(yes), Some(no)] = *branches {
                (yes, no)
            } else {
                continue;
            };
            let mut ids = Vec::with_capacity(checks.len());
            for (part, check) in checks.iter().enumerate() {
                let mut node = parent.clone();
                node.site.span =
                    function.span.start + check.span.start..function.span.start + check.span.end;
                node.title.clone_from(&check.title);
                let pass = check.on_true.map_or(yes, |target| ids[target]);
                let fail = check.on_false.map_or(no, |target| ids[target]);
                node.kind = if pass == fail {
                    Kind::Statement
                } else {
                    Kind::Condition
                };
                let vertex = if part + 1 == checks.len() {
                    self.vertices[first] = node;
                    first
                } else {
                    node.key.push_str(&format!(":check:{part}"));
                    self.vertices.push(node);
                    self.vertices.len() - 1
                };
                ids.push(vertex);
                if pass == fail {
                    self.connect(vertex, pass, "", None, false);
                } else {
                    self.connect(vertex, pass, "True", None, false);
                    self.connect(vertex, fail, "False", None, false);
                }
            }
        }
    }

    pub fn place_unconnected_last(&mut self) {
        if self.edges.is_empty() {
            return;
        }
        let mut connected = vec![false; self.vertices.len()];
        for edge in &self.edges {
            connected[edge.from] = true;
            connected[edge.to] = true;
        }
        let last = self
            .vertices
            .iter()
            .map(|vertex| vertex.rank)
            .max()
            .unwrap_or_default();
        for (vertex, connected) in self.vertices.iter_mut().zip(connected) {
            if !connected {
                vertex.rank = last + 1;
            }
        }
    }

    pub fn arrange(&mut self) {
        // The control-flow model has a common exit. Explicit returns are already
        // terminal in the diagram and don't need a line across every later block.
        let mut keep = vec![false; self.vertices.len()];
        self.edges.retain(|edge| {
            let source = &self.vertices[edge.from];
            if self.vertices[edge.to].kind == Kind::Exit && source.kind == Kind::Return {
                return false;
            }
            keep[edge.to] = true;
            true
        });
        let mut remap = Vec::with_capacity(self.vertices.len());
        let mut next = 0;
        self.vertices.retain(|vertex| {
            let visible = vertex.kind != Kind::Exit || keep[remap.len()];
            remap.push(next);
            if visible {
                next += 1;
            }
            visible
        });
        for edge in &mut self.edges {
            edge.from = remap[edge.from];
            edge.to = remap[edge.to];
        }
        self.root = self.root.map(|root| remap[root]);
        // Ignore back edges only for ranking. A loop still needs its return edge for navigation.
        let mut outgoing = vec![Vec::new(); self.vertices.len()];
        let mut incoming = vec![0; self.vertices.len()];
        for edge in &self.edges {
            outgoing[edge.from].push(edge.to);
            incoming[edge.to] += 1;
        }
        let mut order = Vec::new();
        let mut state = vec![0; self.vertices.len()];
        for start in (0..state.len())
            .filter(|&id| incoming[id] == 0)
            .chain(0..state.len())
        {
            let mut stack = vec![(start, false)];
            while let Some((id, closing)) = stack.pop() {
                if closing {
                    state[id] = 2;
                    order.push(id);
                } else if state[id] == 0 {
                    state[id] = 1;
                    stack.push((id, true));
                    for &child in outgoing[id].iter().rev() {
                        if state[child] == 0 {
                            stack.push((child, false));
                        }
                    }
                }
            }
        }
        state.fill(0);
        for id in order.into_iter().rev() {
            state[id] = 1;
            for &child in &outgoing[id] {
                if state[child] == 0 {
                    self.vertices[child].rank =
                        self.vertices[child].rank.max(self.vertices[id].rank + 1);
                }
            }
        }
    }
}
