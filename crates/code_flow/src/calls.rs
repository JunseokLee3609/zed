use crate::analysis::{Function, Graph, Kind, Site, Source, Vertex, children, code, field};
use collections::{HashMap, HashSet};
use std::{
    collections::VecDeque,
    ops::Range,
    path::{Path, PathBuf},
    sync::Arc,
};
use tree_sitter::Node;

#[derive(Debug, Clone)]
pub struct Call {
    pub name: String,
    pub span: Range<usize>,
    pub arguments: Vec<String>,
    pub argument_of: Option<String>,
    member: bool,
    constructor: bool,
}

impl Call {
    pub fn relation(&self, direct: &str) -> String {
        self.argument_of.as_ref().map_or_else(
            || direct.to_owned(),
            |receiver| format!("Passed to {receiver}"),
        )
    }
}

fn function_argument<'a>(mut argument: Node<'a>, text: &str) -> Option<Node<'a>> {
    loop {
        match argument.kind() {
            "identifier" | "qualified_identifier" | "template_function" | "lambda_expression" => {
                return Some(argument);
            }
            "parenthesized_expression" => argument = argument.named_child(0)?,
            "pointer_expression" if code(argument, text).starts_with('&') => {
                argument = field(argument, "argument")?;
            }
            _ => return None,
        }
    }
}

pub fn parameters(node: Node<'_>, text: &str) -> (Vec<String>, usize) {
    let mut current = node;
    let mut types = vec![];
    let mut required = 0;
    while let Some(declarator) = field(current, "declarator") {
        if let Some(list) = field(declarator, "parameters") {
            for parameter in children(list) {
                if code(parameter, text) == "void" {
                    continue;
                }
                if parameter.kind() != "optional_parameter_declaration" {
                    required += 1;
                }
                types.push(
                    field(parameter, "type")
                        .map_or("", |ty| code(ty, text))
                        .to_owned(),
                );
            }
            break;
        }
        current = declarator;
    }
    (types, required)
}

pub fn collect(function: Node<'_>, text: &str) -> Vec<Call> {
    let mut stack: Vec<_> = children(function).collect();
    let mut calls = Vec::new();
    let mut bindings = HashMap::<&str, Vec<Range<usize>>>::default();
    while let Some(node) = stack.pop() {
        if matches!(node.kind(), "lambda_expression" | "function_definition") {
            continue;
        }
        if matches!(
            node.kind(),
            "parameter_declaration"
                | "optional_parameter_declaration"
                | "declaration"
                | "for_range_loop"
                | "init_declarator"
        ) {
            for declaration in node.children_by_field_name("declarator", &mut node.walk()) {
                if declaration.kind() == "function_declarator"
                    || field(declaration, "value")
                        .or_else(|| field(node, "value"))
                        .is_some_and(|value| value.kind() == "lambda_expression")
                {
                    continue;
                }
                let identifier = crate::analysis::declarator(declaration);
                bindings.entry(code(identifier, text)).or_default().push(
                    identifier.start_byte()
                        ..crate::data::scope_end(declaration, function.end_byte()),
                );
            }
        }
        let initializer = field(node, "value").filter(|value| {
            node.kind() == "init_declarator"
                && matches!(value.kind(), "argument_list" | "initializer_list")
                && field(node, "declarator").is_some_and(|name| name.kind() == "identifier")
        });
        let target = match node.kind() {
            "init_declarator" if initializer.is_some() => node
                .parent()
                .and_then(|declaration| field(declaration, "type"))
                .filter(|ty| {
                    matches!(
                        ty.kind(),
                        "type_identifier" | "qualified_identifier" | "template_type"
                    )
                }),
            "call_expression" => field(node, "function"),
            "new_expression" => field(node, "type"),
            "field_initializer" => node.named_child(0),
            _ => None,
        };
        if let Some(target) = target {
            let member = target.kind() == "field_expression";
            let name = field(target, "field").unwrap_or(target);
            let raw = code(name, text);
            let qualified = raw
                .split('<')
                .next()
                .unwrap_or(raw)
                .trim_start_matches("::");
            let offset = raw.len() - raw.trim_start_matches("::").len()
                + qualified.rfind("::").map_or(0, |i| i + 2);
            let mut arguments = Vec::new();
            if let Some(list) = initializer
                .or_else(|| field(node, "arguments"))
                .or_else(|| children(node).find(|n| n.kind() == "argument_list"))
            {
                for argument in children(list) {
                    if node.kind() == "call_expression"
                        && let Some(argument) = function_argument(argument, text)
                    {
                        let (name, span) = if argument.kind() == "lambda_expression" {
                            let position = argument.start_position();
                            (
                                format!("λ{}:{}", position.row + 1, position.column + 1),
                                argument.start_byte()..argument.start_byte() + 1,
                            )
                        } else {
                            let raw = code(argument, text);
                            let name = raw
                                .split('<')
                                .next()
                                .unwrap_or(raw)
                                .trim_start_matches("::");
                            let start = argument.start_byte() + raw.len()
                                - raw.trim_start_matches("::").len()
                                + name.rfind("::").map_or(0, |index| index + 2);
                            (name.to_owned(), start..argument.end_byte())
                        };
                        calls.push(Call {
                            name,
                            span: span.start - function.start_byte()
                                ..span.end - function.start_byte(),
                            arguments: Vec::new(),
                            argument_of: Some(short(qualified).to_owned()),
                            member: false,
                            constructor: false,
                        });
                    }
                    let ty = match argument.kind() {
                        "number_literal" if code(argument, text).contains('.') => "double",
                        "number_literal" => "int",
                        "true" | "false" => "bool",
                        "char_literal" => "char",
                        "string_literal" => "const char*",
                        _ => "",
                    };
                    arguments.push(ty.to_string());
                }
            }
            calls.push(Call {
                name: qualified.to_string(),
                argument_of: None,
                member,
                constructor: initializer.is_some() || node.kind() == "new_expression",
                span: name.start_byte() + offset - function.start_byte()
                    ..name.end_byte() - function.start_byte(),
                arguments,
            });
        }
        stack.extend(children(node));
    }
    calls.retain(|call| {
        call.argument_of.is_none()
            || bindings.get(call.name.as_str()).is_none_or(|ranges| {
                !ranges
                    .iter()
                    .any(|range| range.contains(&(function.start_byte() + call.span.start)))
            })
    });
    calls.sort_by_key(|call| call.span.start);
    calls
}

#[derive(Clone, Default)]
pub struct Semantic {
    pub targets: HashMap<Site, Site>,
    pub incoming: Vec<(Site, Site)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Symbol {
    pub path: PathBuf,
    pub index: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Direction {
    Both,
    Incoming,
    Outgoing,
}

#[derive(Default, Clone)]
pub struct Index {
    pub files: HashMap<PathBuf, Arc<Source>>,
    definitions: HashMap<String, Vec<Symbol>>,
    callers: HashMap<String, Vec<(Symbol, usize)>>,
    targets: HashMap<Symbol, Arc<[Option<Symbol>]>>,
}

fn short(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

impl Index {
    pub fn has_definition(&self, name: &str) -> bool {
        self.definitions
            .get(short(name))
            .is_some_and(|items| !items.is_empty())
    }
    fn invalidate_callers(&mut self, name: &str) {
        if !self.targets.is_empty()
            && let Some(callers) = self.callers.get(short(name))
        {
            for (caller, _) in callers {
                self.targets.remove(caller);
            }
        }
    }

    fn inferred_targets(&mut self, symbol: &Symbol) -> Arc<[Option<Symbol>]> {
        if let Some(cached) = self.targets.get(symbol) {
            return cached.clone();
        }
        let targets: Arc<[_]> = self
            .function(symbol)
            .calls
            .iter()
            .map(|call| self.infer(symbol, call))
            .collect();
        self.targets.insert(symbol.clone(), targets.clone());
        targets
    }

    pub fn remove(&mut self, path: &Path) {
        if let Some(old) = self.files.remove(path) {
            for (index, function) in old.functions.iter().enumerate() {
                self.targets.remove(&Symbol {
                    path: path.to_owned(),
                    index,
                });
                self.invalidate_callers(&function.name);
                if let Some(items) = self.definitions.get_mut(short(&function.name)) {
                    items.retain(|item| item.path != path);
                }
                for call in function.calls.iter() {
                    if let Some(items) = self.callers.get_mut(short(&call.name)) {
                        items.retain(|(item, _)| item.path != path);
                    }
                }
            }
        }
    }

    pub fn update(&mut self, path: PathBuf, source: Arc<Source>) {
        self.remove(&path);
        for (index, function) in source.functions.iter().enumerate() {
            self.invalidate_callers(&function.name);
            let symbol = Symbol {
                path: path.clone(),
                index,
            };
            self.definitions
                .entry(short(&function.name).to_owned())
                .or_default()
                .push(symbol.clone());
            for (id, call) in function.calls.iter().enumerate() {
                self.callers
                    .entry(short(&call.name).to_owned())
                    .or_default()
                    .push((symbol.clone(), id));
            }
        }
        self.files.insert(path, source);
    }

    pub fn function(&self, symbol: &Symbol) -> &Function {
        &self.files[&symbol.path].functions[symbol.index]
    }

    pub fn locate(&self, site: &Site) -> Option<Symbol> {
        let source = self.files.get(&site.path)?;
        let index = source
            .functions
            .iter()
            .enumerate()
            .filter(|(_, function)| {
                function.span.contains(&site.span.start)
                    || function.name_range.contains(&site.span.start)
            })
            .min_by_key(|(_, function)| function.span.len())?
            .0;
        Some(Symbol {
            path: site.path.clone(),
            index,
        })
    }

    pub fn resolve(
        &self,
        caller: &Symbol,
        call: &Call,
        semantic: &Semantic,
    ) -> Option<(Symbol, bool)> {
        let site = self.call_site(caller, call);
        self.resolve_site(&site, semantic, || self.infer(caller, call))
    }

    pub fn resolve_site(
        &self,
        site: &Site,
        semantic: &Semantic,
        infer: impl FnOnce() -> Option<Symbol>,
    ) -> Option<(Symbol, bool)> {
        if let Some(target) = semantic.targets.get(site) {
            // clangd may point at a project header declaration before its definition is indexed.
            self.files.get(&target.path)?;
            if let Some(symbol) = self.locate(target)
                && (self
                    .function(&symbol)
                    .name_range
                    .contains(&target.span.start)
                    || self.function(&symbol).span.start == target.span.start)
            {
                return Some((symbol, false));
            }
        }
        infer().map(|symbol| (symbol, true))
    }

    fn infer(&self, caller: &Symbol, call: &Call) -> Option<Symbol> {
        let name = &self.function(caller).name;
        let scope = name.rsplit_once("::").map_or("", |(scope, _)| scope);
        let mut best = None;
        let mut high = 0;
        for candidate in self.definitions.get(short(&call.name))? {
            let function = self.function(candidate);
            if function.local && candidate.path != caller.path {
                continue;
            }
            if function.lambda {
                let Some((owner, _)) = function.name.rsplit_once("::") else {
                    continue;
                };
                if candidate.path != caller.path
                    || !(name == owner || name.starts_with(&format!("{owner}::")))
                    || function.anonymous
                        && self.function(caller).span.start + call.span.start != function.span.start
                {
                    continue;
                }
            }
            if call.argument_of.is_some() {
                // A bare value is not a call with zero arguments. Only infer a reference
                // to a visible, unambiguous function. clangd can resolve other cases.
                if !function.lambda && candidate.path != caller.path {
                    let imported = self.files[&caller.path].imports.iter().any(|import| {
                        import.kind == Kind::File
                            && import.name.rsplit('/').next()
                                == candidate.path.file_name().and_then(|name| name.to_str())
                    });
                    if !imported {
                        continue;
                    }
                }
                if !function.lambda
                    && !call.name.contains("::")
                    && let Some((parent, _)) = function.name.rsplit_once("::")
                    && parent != scope
                    && !scope.starts_with(&format!("{parent}::"))
                    && !self.files[&caller.path].imports.iter().any(|import| {
                        import.kind == Kind::Namespace
                            && (import.name == parent || import.name == function.name)
                    })
                {
                    continue;
                }
            } else if call.arguments.len() < function.required
                || (call.arguments.len() > function.parameters.len()
                    && !function.signature.contains("..."))
            {
                continue;
            }
            if call.constructor {
                let Some((class, method)) = function.name.rsplit_once("::") else {
                    continue;
                };
                if short(class) != method
                    || (call.name.contains("::")
                        && class != call.name
                        && class != format!("{scope}::{}", call.name))
                {
                    continue;
                }
            } else if call.name.contains("::")
                && function.name != call.name
                && function.name != format!("{scope}::{}", call.name)
            {
                continue;
            }
            if call.member && !function.name.contains("::") {
                continue;
            }
            let exact_scope = !call.member
                && (function.name == format!("{scope}::{}", call.name)
                    || function.name == call.name && scope.is_empty());
            let mut score = 1
                + 10 * usize::from(exact_scope)
                + 20 * usize::from(function.local)
                + 30 * usize::from(function.lambda);
            for (ty, argument) in function.parameters.iter().zip(&call.arguments) {
                if !argument.is_empty() && ty == argument {
                    score += 1;
                }
            }
            if score > high {
                high = score;
                best = Some(candidate.clone());
            } else if score == high {
                best = None;
            }
        }
        best
    }

    pub fn call_site(&self, caller: &Symbol, call: &Call) -> Site {
        let start = self.function(caller).span.start;
        Site {
            path: caller.path.clone(),
            span: start + call.span.start..start + call.span.end,
        }
    }

    pub fn file_graph(
        &mut self,
        cursor: &Site,
        semantic: &Semantic,
        include_anonymous: bool,
    ) -> Graph {
        let (mut graph, _) = self.file_definitions(cursor, semantic, include_anonymous);
        graph.arrange();
        graph.place_unconnected_last();
        graph
    }

    pub fn all_functions(
        &mut self,
        cursor: &Site,
        semantic: &Semantic,
        options: &super::Preferences,
        expanded: &HashSet<String>,
    ) -> Graph {
        let (graph, seen) = self.file_definitions(cursor, semantic, true);
        let mut graph = self.expand_calls(graph, seen, semantic, options, expanded, false);
        graph.place_unconnected_last();
        graph.overview = graph
            .vertices
            .iter()
            .all(|node| node.kind == Kind::Function);
        graph
    }

    fn file_definitions(
        &mut self,
        cursor: &Site,
        semantic: &Semantic,
        include_anonymous: bool,
    ) -> (Graph, HashMap<Symbol, usize>) {
        let mut graph = Graph::default();
        let mut seen = HashMap::default();
        let Some(source) = self.files.get(&cursor.path).cloned() else {
            return (graph, seen);
        };
        let mut definitions = HashMap::default();
        for (index, function) in source.functions.iter().enumerate() {
            if function.anonymous && !include_anonymous {
                continue;
            }
            let id = graph.add_function(&cursor.path, function);
            if function.span.contains(&cursor.span.start)
                || function.name_range.contains(&cursor.span.start)
            {
                graph.root = Some(id);
            }
            definitions.insert(index, id);
            seen.insert(
                Symbol {
                    path: cursor.path.clone(),
                    index,
                },
                id,
            );
        }
        for (index, function) in source.functions.iter().enumerate() {
            let Some(&from) = definitions.get(&index) else {
                continue;
            };
            let caller = Symbol {
                path: cursor.path.clone(),
                index,
            };
            let targets = self.inferred_targets(&caller);
            for (call, inferred) in function.calls.iter().zip(targets.iter()) {
                let site = self.call_site(&caller, call);
                if let Some((target, uncertain)) =
                    self.resolve_site(&site, semantic, || inferred.clone())
                    && target.path == cursor.path
                    && let Some(&to) = definitions.get(&target.index)
                {
                    let direct = if from == to { "Recursive" } else { "Call" };
                    graph.connect(from, to, &call.relation(direct), Some(site), uncertain);
                }
            }
        }
        (graph, seen)
    }

    pub fn graph(
        &self,
        root: Symbol,
        semantic: &Semantic,
        options: &super::Preferences,
        expanded: &HashSet<String>,
    ) -> Graph {
        let mut graph = Graph::default();
        let root_id = graph.add_function(&root.path, self.function(&root));
        graph.root = Some(root_id);
        let mut seen = HashMap::default();
        seen.insert(root, root_id);
        self.expand_calls(graph, seen, semantic, options, expanded, true)
    }

    fn expand_calls(
        &self,
        mut graph: Graph,
        mut seen: HashMap<Symbol, usize>,
        semantic: &Semantic,
        options: &super::Preferences,
        expanded: &HashSet<String>,
        include_root: bool,
    ) -> Graph {
        let mut starts = seen
            .iter()
            .filter(|(_, id)| {
                (include_root && Some(**id) == graph.root)
                    || expanded.contains(&graph.vertices[**id].key)
            })
            .collect::<Vec<_>>();
        starts.sort_unstable_by_key(|(_, id)| **id);
        let mut queue: VecDeque<_> = starts
            .into_iter()
            .map(|(symbol, _)| (symbol.clone(), 0, Direction::Both))
            .collect();
        let mut visited = HashSet::default();
        let mut bodies = HashSet::default();
        let mut emitted = graph
            .edges
            .iter()
            .filter_map(|edge| Some((edge.from, edge.to, edge.site.as_ref()?.span.start)))
            .collect::<HashSet<_>>();
        let mut external = HashMap::default();
        while let Some((symbol, depth, direction)) = queue.pop_front() {
            if !visited.insert((symbol.clone(), direction)) {
                continue;
            }
            let id = seen[&symbol];
            let function = self.function(&symbol);
            let open = expanded.contains(&graph.vertices[id].key);
            if open && bodies.insert(id) {
                graph.expand(id, function, expanded);
            }
            if depth >= options.depth && !open {
                continue;
            }
            let mut links = Vec::new();
            // Walking back out of a callee would pull in every other user of a
            // shared helper. Keep the two halves of the call hierarchy separate.
            if direction != Direction::Incoming {
                for call in function.calls.iter() {
                    let site = self.call_site(&symbol, call);
                    if let Some((target, uncertain)) = self.resolve(&symbol, call, semantic) {
                        links.push((
                            symbol.clone(),
                            target,
                            site,
                            uncertain,
                            call.relation("Callee"),
                        ));
                    } else if call.argument_of.is_none() && options.show_library(&call.name) {
                        let target = semantic.targets.get(&site);
                        let key = format!("external:{}:{:?}", call.name, target);
                        let target_id = *external.entry(key.clone()).or_insert_with(|| {
                            let next = graph.vertices.len();
                            graph.vertices.push(Vertex {
                                key,
                                title: call.name.clone(),
                                detail: target.map_or_else(
                                    || "Unresolved call".into(),
                                    |target| target.path.display().to_string(),
                                ),
                                site: target.cloned().unwrap_or_else(|| site.clone()),
                                kind: Kind::External,
                                rank: 0,
                            });
                            next
                        });
                        graph.connect(id, target_id, "External", Some(site), target.is_none());
                    }
                }
            }
            if Some(id) == graph.root {
                for (caller, site) in &semantic.incoming {
                    if let Some(caller) = self.locate(site).or_else(|| self.locate(caller))
                        && caller != symbol
                    {
                        let function = self.function(&caller);
                        let label = function
                            .calls
                            .iter()
                            .find(|call| function.span.start + call.span.start == site.span.start)
                            .map_or_else(|| "Reference".to_owned(), |call| call.relation("Caller"));
                        links.push((caller, symbol.clone(), site.clone(), false, label));
                    }
                }
            }
            if direction != Direction::Outgoing
                && let Some(callers) = self.callers.get(short(&function.name))
            {
                for (caller, call_id) in callers {
                    let call = &self.function(caller).calls[*call_id];
                    if let Some((target, uncertain)) = self.resolve(caller, call, semantic)
                        && target == symbol
                    {
                        links.push((
                            caller.clone(),
                            target,
                            self.call_site(caller, call),
                            uncertain,
                            call.relation("Caller"),
                        ));
                    }
                }
            }
            links.sort_by_key(|(_, _, site, uncertain, _)| {
                (site.path.clone(), site.span.start, *uncertain)
            });
            for (from, to, site, uncertain, relation) in links {
                let (next, side) = if from == symbol {
                    (&to, Direction::Outgoing)
                } else {
                    (&from, Direction::Incoming)
                };
                if !seen.get(next).is_some_and(|&id| Some(id) == graph.root)
                    && !visited.contains(&(next.clone(), side))
                {
                    queue.push_back((next.clone(), depth + 1, side));
                }
                for endpoint in [&from, &to] {
                    if !seen.contains_key(endpoint) {
                        let id = graph.add_function(&endpoint.path, self.function(endpoint));
                        seen.insert(endpoint.clone(), id);
                    }
                }
                if !emitted.insert((seen[&from], seen[&to], site.span.start)) {
                    continue;
                }
                let label = if from == to && matches!(relation.as_str(), "Caller" | "Callee") {
                    "Recursive"
                } else {
                    &relation
                };
                graph.connect(seen[&from], seen[&to], label, Some(site), uncertain);
            }
        }
        // A visible statement is the call's origin. Drawing a second arrow from
        // the enclosing function would count the same call twice.
        if !expanded.is_empty() {
            for edge in &mut graph.edges {
                if let Some(site) = &edge.site
                    && expanded.contains(&graph.vertices[edge.from].key)
                    && let Some((block, _)) = graph
                        .vertices
                        .iter()
                        .enumerate()
                        .filter(|(_, node)| {
                            !matches!(node.kind, Kind::Function | Kind::External)
                                && node.site.path == site.path
                                && node.site.span.contains(&site.span.start)
                        })
                        .min_by_key(|(_, node)| node.site.span.len())
                {
                    edge.from = block;
                }
            }
        }
        graph.arrange();
        graph
    }
}
