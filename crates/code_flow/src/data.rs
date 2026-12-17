use crate::{
    analysis::{Graph, Kind, Site, Vertex, children, code, declarator, field},
    calls::{Index, Semantic, Symbol},
};
use collections::{HashMap, HashSet};
use std::ops::Range;
use tree_sitter::Node;

#[derive(Default)]
struct Access {
    writes: HashSet<String>,
    reads: HashSet<String>,
    indirect: bool,
}

struct Binding {
    scope: Range<usize>,
    alias: Option<(String, bool)>,
}

fn binding_at<'a>(
    bindings: &'a HashMap<String, Vec<Binding>>,
    name: &str,
    offset: usize,
) -> Option<&'a Binding> {
    bindings
        .get(name)?
        .iter()
        .filter(|binding| binding.scope.contains(&offset))
        .max_by_key(|binding| binding.scope.start)
}

pub(crate) fn scope_end(mut node: Node<'_>, fallback: usize) -> usize {
    while let Some(parent) = node.parent() {
        if matches!(
            parent.kind(),
            "compound_statement"
                | "for_statement"
                | "for_range_loop"
                | "if_statement"
                | "while_statement"
                | "switch_statement"
        ) {
            return parent.end_byte();
        }
        node = parent;
    }
    fallback
}

fn collect(node: Node<'_>, text: &str, access: &mut Access) {
    match node.kind() {
        "function_definition" | "lambda_expression" | "type_identifier" | "field_identifier" => {
            return;
        }
        "identifier" => {
            access.reads.insert(code(node, text).into());
            return;
        }
        "declaration" => {
            for child in children(node) {
                if child.kind().contains("declarator") || child.kind() == "identifier" {
                    let target = declarator(child);
                    access.writes.insert(code(target, text).into());
                    if let Some(value) = field(child, "value") {
                        collect(value, text, access);
                    }
                    if code(child, text).starts_with(['*', '&']) {
                        access.indirect = true;
                    }
                }
            }
            return;
        }
        "assignment_expression" | "update_expression" => {
            if let Some(left) = field(node, "left").or_else(|| field(node, "argument")) {
                if left.kind() == "identifier" {
                    access.writes.insert(code(left, text).into());
                } else {
                    access.indirect = true;
                    access
                        .writes
                        .insert(code(left, text).trim_start_matches('*').into());
                }
                if field(node, "operator").is_none_or(|operator| code(operator, text) != "=")
                    || access.indirect
                {
                    collect(left, text, access);
                }
            }
            if let Some(right) = field(node, "right") {
                collect(right, text, access);
            }
            return;
        }
        "pointer_expression" | "field_expression" | "subscript_expression" => {
            access.indirect = true
        }
        "call_expression" => {
            if let Some(args) = field(node, "arguments") {
                collect(args, text, access);
            }
            if let Some(receiver) =
                field(node, "function").and_then(|function| field(function, "argument"))
            {
                collect(receiver, text, access);
            }
            return;
        }
        _ => {}
    }
    for child in children(node) {
        collect(child, text, access);
    }
}

impl Index {
    pub fn data(&self, symbol: &Symbol, syntax: Node<'_>, semantic: &Semantic) -> Graph {
        let mut graph = Graph::default();
        let source = &self.files[&symbol.path];
        let function = self.function(symbol);
        let syntax = source.syntax(syntax);
        let text = &source.text;
        let mut inputs = HashMap::default();
        let mut bindings = HashMap::<String, Vec<Binding>>::default();
        let mut blocks = HashMap::default();
        let mut accesses = HashMap::default();
        let mut stack = vec![syntax];
        let mut declarations = Vec::new();
        while let Some(node) = stack.pop() {
            if matches!(node.kind(), "function_definition" | "lambda_expression")
                && node.byte_range() != function.span
                && !node.byte_range().contains(&function.span.start)
            {
                continue;
            }
            if matches!(
                node.kind(),
                "parameter_declaration" | "optional_parameter_declaration"
            ) && function.span.contains(&node.start_byte())
            {
                if let Some(name) = field(node, "declarator").map(declarator) {
                    declarations.push((
                        code(name, text).to_string(),
                        node.byte_range(),
                        "Parameter",
                    ));
                }
            }
            if node.kind() == "declaration" {
                for decl in children(node).filter(|child| {
                    child.kind().contains("declarator") || child.kind() == "identifier"
                }) {
                    let target = declarator(decl);
                    let name = code(target, text).to_string();
                    if !function.span.contains(&node.start_byte()) {
                        if !code(decl, text).contains('(') {
                            declarations.push((name, node.byte_range(), "Global"));
                        }
                        continue;
                    }
                    let alias = field(decl, "value").and_then(|value| {
                        let expression = code(value, text);
                        if code(decl, text).starts_with('&') {
                            Some((expression.to_owned(), true))
                        } else {
                            expression
                                .strip_prefix('&')
                                .map(|value| (value.trim().to_owned(), false))
                        }
                    });
                    bindings.entry(name).or_default().push(Binding {
                        scope: target.start_byte()..scope_end(node, function.span.end),
                        alias,
                    });
                }
            }
            stack.extend(children(node));
        }
        let add = |graph: &mut Graph, span: Range<usize>, kind: Kind, detail: &str| {
            let id = graph.vertices.len();
            let title = text
                .get(span.clone())
                .unwrap_or_default()
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ");
            graph.vertices.push(Vertex {
                key: format!("{}:data:{}:{id}", function.name, title),
                title,
                detail: detail.into(),
                site: Site {
                    path: symbol.path.clone(),
                    span,
                },
                kind,
                rank: 0,
            });
            id
        };
        let flow = &function.body;
        let mut incoming = vec![Vec::new(); flow.blocks.len()];
        for (from, to, _) in &flow.links {
            incoming[*to].push(*from);
        }
        let mut used = HashSet::default();
        for (id, block) in flow.blocks.iter().enumerate().rev() {
            if block.kind == Kind::Exit {
                continue;
            }
            let span = function.span.start + block.span.start..function.span.start + block.span.end;
            let Some(node) = syntax.named_descendant_for_byte_range(span.start, span.end) else {
                continue;
            };
            let mut access = Access::default();
            if matches!(block.kind, Kind::Loop | Kind::Condition) {
                if let Some(test) = field(node, "condition").or_else(|| field(node, "right")) {
                    collect(test, text, &mut access);
                } else if node.kind() == "parenthesized_expression" {
                    collect(node, text, &mut access);
                }
            } else {
                collect(node, text, &mut access);
            }
            if node.kind() != "declaration" {
                let alias = |name: &String| {
                    let (target, reference) =
                        binding_at(&bindings, name, span.start)?.alias.as_ref()?;
                    (*reference || access.indirect).then(|| target.clone())
                };
                let writes: Vec<_> = access.writes.iter().filter_map(alias).collect();
                let reads: Vec<_> = access.reads.iter().filter_map(alias).collect();
                access.indirect |= !writes.is_empty() || !reads.is_empty();
                access.writes.extend(writes);
                access.reads.extend(reads);
            }
            if access.reads.is_empty()
                && access.writes.is_empty()
                && !block.title.starts_with("return")
                && block.kind != Kind::Call
            {
                continue;
            }
            let vertex = add(&mut graph, span, block.kind, &function.name);
            used.extend(access.reads.iter().cloned());
            blocks.insert(id, vertex);
            accesses.insert(id, access);
        }
        declarations.sort_by_key(|(_, range, _)| range.start);
        for (name, span, kind) in declarations {
            if !used.contains(&name) {
                continue;
            }
            let indirect = text
                .get(span.clone())
                .is_some_and(|value| value.contains(['&', '*']));
            let input = add(&mut graph, span, Kind::Statement, kind);
            inputs.insert(name, (input, indirect));
        }
        // Walk backwards on every incoming path. Only a definite write kills an older definition.
        for block_id in 0..flow.blocks.len() {
            let Some(access) = accesses.get(&block_id) else {
                continue;
            };
            let mut reads: Vec<_> = access.reads.iter().collect();
            reads.sort();
            for name in reads {
                let binding = binding_at(
                    &bindings,
                    name,
                    graph.vertices[blocks[&block_id]].site.span.start,
                );
                let mut todo = incoming[block_id].clone();
                let mut seen = HashSet::default();
                let mut input = block_id == flow.entry;
                while let Some(previous) = todo.pop() {
                    if !seen.insert(previous) {
                        continue;
                    }
                    if let Some(definition) = accesses.get(&previous)
                        && definition.writes.contains(name)
                        && binding.map(|item| item.scope.start)
                            == binding_at(
                                &bindings,
                                name,
                                graph.vertices[blocks[&previous]]
                                    .site
                                    .span
                                    .end
                                    .saturating_sub(1),
                            )
                            .map(|item| item.scope.start)
                    {
                        graph.connect(
                            blocks[&previous],
                            blocks[&block_id],
                            name,
                            None,
                            access.indirect || definition.indirect,
                        );
                        if !definition.indirect {
                            continue;
                        }
                    }
                    input |= previous == flow.entry;
                    todo.extend(&incoming[previous]);
                }
                if input
                    && binding.is_none()
                    && let Some(&(origin, indirect)) = inputs.get(name)
                {
                    graph.connect(
                        origin,
                        blocks[&block_id],
                        name,
                        None,
                        indirect || access.indirect,
                    );
                }
            }
        }
        let mut callees = HashMap::default();
        for call in function.calls.iter() {
            if call.argument_of.is_some() {
                continue;
            }
            let Some((target, uncertain)) = self.resolve(symbol, call, semantic) else {
                continue;
            };
            let Some((id, _)) = flow
                .blocks
                .iter()
                .enumerate()
                .filter(|(id, block)| {
                    blocks.contains_key(id) && block.span.contains(&call.span.start)
                })
                .min_by_key(|(_, block)| block.span.len())
            else {
                continue;
            };
            let callee = self.function(&target);
            let callee_id = *callees
                .entry(target.clone())
                .or_insert_with(|| graph.add_function(&target.path, callee));
            let site = self.call_site(symbol, call);
            if !call.arguments.is_empty() {
                graph.connect(
                    blocks[&id],
                    callee_id,
                    "Argument",
                    Some(site.clone()),
                    uncertain,
                );
            }
            if !callee.signature.starts_with("void ")
                && (!accesses[&id].writes.is_empty() || flow.blocks[id].title.starts_with("return"))
            {
                graph.connect(
                    callee_id,
                    blocks[&id],
                    "Return value",
                    Some(site),
                    uncertain,
                );
            }
        }
        graph.arrange();
        graph.place_unconnected_last();
        graph
    }
}
