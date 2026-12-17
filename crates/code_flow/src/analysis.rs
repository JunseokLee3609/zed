use std::{ops::Range, path::PathBuf, sync::Arc};
use tree_sitter::Node;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Site {
    pub path: PathBuf,
    pub span: Range<usize>,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: String,
    pub signature: String,
    pub name_range: Range<usize>,
    pub span: Range<usize>,
    pub body: Arc<crate::control::Flow>,
    pub calls: Arc<[crate::calls::Call]>,
    pub parameters: Vec<String>,
    pub required: usize,
    pub local: bool,
    pub lambda: bool,
    pub anonymous: bool,
    pub callback_label: Option<String>,
    pub incomplete: bool,
    nested: bool,
}

#[derive(Clone)]
pub struct Declaration {
    pub name: String,
    pub span: Range<usize>,
    pub kind: Kind,
    pub bases: Vec<String>,
}
#[derive(Clone)]
pub struct Import {
    pub name: String,
    pub span: Range<usize>,
    pub kind: Kind,
}

#[derive(Default)]
pub struct Source {
    pub declarations: Vec<Declaration>,
    pub imports: Vec<Import>,
    pub text: Arc<str>,
    pub functions: Vec<Function>,
    pub lambda_count: usize,
    pub incomplete: bool,
    pub outline_only: bool,
    recovered: Option<tree_sitter::Tree>,
    pub lines: Vec<usize>,
}

pub fn field<'a>(node: Node<'a>, name: &str) -> Option<Node<'a>> {
    node.child_by_field_name(name)
}

pub fn children(node: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    let mut cursor = node.walk();
    node.named_children(&mut cursor)
        .filter(|child| !child.is_extra())
        .collect::<Vec<_>>()
        .into_iter()
}

pub fn code<'a>(node: Node<'_>, text: &'a str) -> &'a str {
    text.get(node.byte_range()).unwrap_or_default()
}

pub fn declarator(mut node: Node<'_>) -> Node<'_> {
    while let Some(inner) = field(node, "declarator").or_else(|| {
        if matches!(
            node.kind(),
            "reference_declarator" | "parenthesized_declarator"
        ) {
            children(node).next()
        } else {
            None
        }
    }) {
        node = inner;
    }
    node
}

fn lambda_label(node: Node<'_>, body: Node<'_>, text: &str) -> Option<String> {
    if node.parent()?.kind() != "argument_list" {
        return None;
    }
    let last = children(body).last();
    if let Some(argument) = node.prev_named_sibling()
        && (argument.kind() == "string_literal"
            || (argument.kind() == "identifier"
                && last.is_some_and(|item| item.kind() == "return_statement")))
    {
        let value = code(argument, text).trim_matches('"');
        if !value.is_empty() {
            return Some(value.to_owned());
        }
    }
    let last = last?;
    let expression = children(last).next()?;
    if last.kind() != "return_statement"
        && !(last.kind() == "expression_statement" && expression.kind() == "call_expression")
    {
        return None;
    }
    let mut operands = vec![expression];
    let mut calls = Vec::new();
    while let Some(operand) = operands.pop() {
        if operand.kind() == "binary_expression"
            && field(operand, "operator").is_some_and(|op| matches!(op.kind(), "||" | "&&"))
        {
            operands.push(field(operand, "right")?);
            operands.push(field(operand, "left")?);
        } else if operand.kind() == "call_expression" {
            let name = field(operand, "function")?;
            calls.push(code(field(name, "field").unwrap_or(name), text));
        } else {
            return Some(
                code(expression, text)
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" "),
            );
        }
    }
    let first = calls.first()?;
    if calls.len() == 1 {
        Some(format!("{first}()"))
    } else if calls.iter().all(|name| name == first) {
        Some(format!("{first}() ×{}", calls.len()))
    } else {
        Some(calls.join(" · "))
    }
}

impl Source {
    pub fn parse(root: Node<'_>, text: Arc<str>) -> Self {
        Self::update(root, text, None, &[])
    }

    pub fn outline(root: Node<'_>, text: Arc<str>) -> Self {
        Self::analyze(root, text, None, &[], true)
    }

    fn recover_root_macros(root: Node<'_>, text: &str) -> Option<tree_sitter::Tree> {
        if !root.has_error() || !text.contains("ClassDef") {
            return None;
        }
        // ROOT reflection macros can absorb the following class terminator in the C++ grammar.
        // Mask only standalone invocations and preserve byte offsets into the editor buffer.
        let mut masked = text.as_bytes().to_owned();
        let mut offset = 0;
        let mut changed = false;
        for line in text.split_inclusive('\n') {
            let statement = line.split_once("//").map_or(line, |(code, _)| code).trim();
            if let Some((name, arguments)) = statement.split_once('(')
                && matches!(
                    name.trim(),
                    "ClassDef"
                        | "ClassDefOverride"
                        | "ClassDefNV"
                        | "ClassDefInline"
                        | "ClassDefInlineOverride"
                        | "ClassDefInlineNV"
                )
                && arguments.trim_end_matches(';').trim_end().ends_with(')')
                && arguments.contains(',')
            {
                let start = offset + line.len() - line.trim_start().len();
                masked.get_mut(start..start + statement.len())?.fill(b' ');
                changed = true;
            }
            offset += line.len();
        }
        if !changed {
            return None;
        }
        let mut parser = tree_sitter::Parser::new();
        parser.set_language(&root.language()).ok()?;
        parser.parse(&masked, None)
    }

    pub fn syntax<'a>(&'a self, original: Node<'a>) -> Node<'a> {
        self.recovered
            .as_ref()
            .map_or(original, |tree| tree.root_node())
    }

    pub fn update(
        root: Node<'_>,
        text: Arc<str>,
        old: Option<&Source>,
        changed: &[Range<usize>],
    ) -> Self {
        Self::analyze(root, text, old, changed, false)
    }

    fn analyze(
        root: Node<'_>,
        text: Arc<str>,
        old: Option<&Source>,
        changed: &[Range<usize>],
        outline_only: bool,
    ) -> Self {
        let recovered = Self::recover_root_macros(root, &text);
        let root = recovered.as_ref().map_or(root, |tree| tree.root_node());
        let previous: collections::HashMap<_, _> = old
            .into_iter()
            .flat_map(|source| &source.functions)
            .map(|function| {
                (
                    (function.name.as_str(), function.signature.as_str()),
                    function,
                )
            })
            .collect();
        let mut source = Self {
            text,
            incomplete: root.has_error(),
            outline_only,
            ..Self::default()
        };
        source.lines = std::iter::once(0)
            .chain(
                source
                    .text
                    .match_indices('\n')
                    .map(|(offset, _)| offset + 1),
            )
            .collect();
        source.scan(root, "", old, &previous, changed);
        source.lambda_count = source
            .functions
            .iter()
            .filter(|function| function.lambda)
            .count();
        source.recovered = recovered;
        source
    }

    fn scan(
        &mut self,
        node: Node<'_>,
        namespace: &str,
        old: Option<&Source>,
        previous: &collections::HashMap<(&str, &str), &Function>,
        changed: &[Range<usize>],
    ) {
        let mut scope = namespace.to_owned();
        match node.kind() {
            "namespace_definition" | "class_specifier" | "struct_specifier" | "union_specifier" => {
                if let Some(name) = field(node, "name") {
                    scope.push_str(code(name, &self.text));
                    if field(node, "body").is_some() {
                        let bases = children(node)
                            .filter(|child| child.kind() == "base_class_clause")
                            .flat_map(children)
                            .filter(|base| base.kind() != "access_specifier")
                            .map(|base| code(base, &self.text).to_string())
                            .collect();
                        self.declarations.push(Declaration {
                            name: scope.clone(),
                            span: name.byte_range(),
                            kind: if node.kind() == "namespace_definition" {
                                Kind::Namespace
                            } else {
                                Kind::Class
                            },
                            bases,
                        });
                    }
                    scope.push_str("::");
                }
            }
            "preproc_include"
            | "import_declaration"
            | "using_declaration"
            | "namespace_alias_definition"
            | "module_declaration" => {
                let target = field(node, "path").or_else(|| children(node).last());
                if let Some(target) = target {
                    let name = code(target, &self.text)
                        .trim_matches(['<', '>', '"'])
                        .to_string();
                    if node.kind() == "module_declaration" {
                        self.declarations.push(Declaration {
                            name,
                            span: target.byte_range(),
                            kind: Kind::Module,
                            bases: Vec::new(),
                        });
                    } else {
                        let kind = match node.kind() {
                            "preproc_include" => Kind::File,
                            "import_declaration" => Kind::Module,
                            _ => Kind::Namespace,
                        };
                        self.imports.push(Import {
                            name,
                            span: target.byte_range(),
                            kind,
                        });
                    }
                }
            }
            "function_definition" | "lambda_expression" | "compound_statement" => {
                let macro_body = node.kind() == "compound_statement"
                    && node
                        .parent()
                        .is_some_and(|parent| parent.kind() == "translation_unit");
                if let Some(body) = field(node, "body").or_else(|| macro_body.then_some(node)) {
                    let identifier = if node.kind() == "lambda_expression" {
                        node.parent()
                            .and_then(|parent| field(parent, "declarator"))
                            .map(declarator)
                    } else {
                        field(node, "declarator").map(declarator)
                    };
                    let name = identifier
                        .map(|id| code(id, &self.text).to_string())
                        .unwrap_or_else(|| {
                            let position = node.start_position();
                            let prefix = if macro_body { "ROOT" } else { "λ" };
                            format!("{prefix}{}:{}", position.row + 1, position.column + 1)
                        });
                    let signature = self
                        .text
                        .get(node.start_byte()..body.start_byte())
                        .unwrap_or_default()
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" ");
                    scope.push_str(&name);
                    let reuse =
                        previous
                            .get(&(scope.as_str(), signature.as_str()))
                            .filter(|function| {
                                (!function.nested || function.span.start == node.start_byte())
                                    && !changed.iter().any(|edit| {
                                        edit.start < node.end_byte()
                                            && edit.end >= node.start_byte()
                                    })
                                    && old.and_then(|source| source.text.get(function.span.clone()))
                                        == self.text.get(node.byte_range())
                            });
                    let name_range = identifier.map(|id| id.byte_range()).unwrap_or_else(|| {
                        node.start_byte()..body.start_byte().max(node.start_byte() + 1)
                    });
                    let callback_label =
                        if node.kind() == "lambda_expression" && identifier.is_none() {
                            lambda_label(node, body, &self.text)
                        } else {
                            None
                        };
                    let (calls, flow) = if let Some(function) = reuse {
                        if !function.nested {
                            self.functions.push(Function {
                                span: node.byte_range(),
                                name_range,
                                callback_label,
                                incomplete: node.has_error(),
                                ..(*function).clone()
                            });
                            return;
                        }
                        (function.calls.clone(), function.body.clone())
                    } else {
                        let flow = if self.outline_only {
                            Arc::default()
                        } else {
                            Arc::new(crate::control::Flow::build(node, body, &self.text))
                        };
                        (crate::calls::collect(node, &self.text).into(), flow)
                    };
                    let (parameters, required) = crate::calls::parameters(node, &self.text);
                    let before = (
                        self.functions.len(),
                        self.declarations.len(),
                        self.imports.len(),
                    );
                    self.functions.push(Function {
                        calls,
                        callback_label,
                        parameters,
                        required,
                        lambda: node.kind() == "lambda_expression",
                        anonymous: node.kind() == "lambda_expression" && identifier.is_none(),
                        local: namespace.is_empty()
                            && signature.split_whitespace().any(|word| word == "static"),
                        name: scope.clone(),
                        signature,
                        span: node.byte_range(),
                        body: flow,
                        name_range,
                        nested: false,
                        incomplete: node.has_error(),
                    });
                    scope.push_str("::");
                    for child in children(node) {
                        self.scan(child, &scope, old, previous, changed);
                    }
                    self.functions[before.0].nested = self.functions.len() > before.0 + 1
                        || self.declarations.len() > before.1
                        || self.imports.len() > before.2;
                    return;
                }
            }
            _ => {}
        }
        for child in children(node) {
            self.scan(child, &scope, old, previous, changed);
        }
    }

    pub fn at(&self, offset: usize) -> Option<&Function> {
        let end = self.functions.partition_point(|function| {
            function.span.start.min(function.name_range.start) <= offset
        });
        self.functions[..end].iter().rev().find(|function| {
            function.span.contains(&offset) || function.name_range.contains(&offset)
        })
    }

    pub fn selection_offset(&self, range: &Range<usize>, reversed: bool) -> usize {
        // The head of a forward selection is exclusive. Stay inside the last
        // selected token even when Vim includes its newline or a UTF-8 character.
        if !reversed
            && !range.is_empty()
            && let Some(text) = self.text.get(range.clone())
            && let Some((offset, _)) = text.trim_end().char_indices().next_back()
        {
            return range.start + offset;
        }
        self.cursor_offset(range.start)
    }

    pub fn cursor_offset(&self, offset: usize) -> usize {
        // A click in the indentation or beyond the last token still belongs
        // to this line. Do not skip blank lines to find an unrelated node.
        let Some(suffix) = self.text.get(offset..) else {
            return offset;
        };
        let rest = suffix.split_once('\n').map_or(suffix, |(line, _)| line);
        let trimmed = rest.trim_start();
        if !trimmed.is_empty() {
            return offset + rest.len() - trimmed.len();
        }
        let prefix = &self.text[..offset];
        let line = prefix.rsplit_once('\n').map_or(prefix, |(_, line)| line);
        line.trim_end()
            .char_indices()
            .next_back()
            .map_or(offset, |(index, _)| offset - line.len() + index)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Function,
    Statement,
    Condition,
    Loop,
    Jump,
    Return,
    Exit,
    Call,
    External,
    Folder,
    File,
    Class,
    Namespace,
    Module,
}

#[derive(Clone, Debug)]
pub struct Vertex {
    pub key: String,
    pub title: String,
    pub detail: String,
    pub site: Site,
    pub kind: Kind,
    pub rank: i32,
}

impl Vertex {
    pub fn function_key(path: &std::path::Path, function: &Function) -> String {
        format!(
            "{}:{}:{}",
            path.display(),
            function.name,
            function.signature
        )
    }

    pub fn function(path: &std::path::Path, function: &Function, rank: i32) -> Self {
        Self {
            key: Self::function_key(path, function),
            title: function.name.clone(),
            detail: function.signature.clone(),
            site: Site {
                path: path.to_owned(),
                span: function.name_range.clone(),
            },
            kind: Kind::Function,
            rank,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub label: String,
    pub site: Option<Site>,
    pub line: Option<usize>,
    pub column: Option<usize>,
    pub uncertain: bool,
}

#[derive(Default)]
pub struct Graph {
    pub overview: bool,
    pub lambda_owners: collections::HashMap<String, String>,
    pub callback_labels: collections::HashMap<String, String>,
    pub vertices: Vec<Vertex>,
    pub edges: Vec<Edge>,
    pub root: Option<usize>,
    pub snippets: collections::HashMap<String, (usize, String)>,
    pub sections: collections::HashMap<String, crate::control::Section>,
}

#[cfg(test)]
impl Graph {
    pub fn overview(path: &std::path::Path, source: &Source) -> Self {
        Self {
            overview: false,
            lambda_owners: Default::default(),
            callback_labels: Default::default(),
            snippets: Default::default(),
            sections: Default::default(),
            root: None,
            edges: Vec::new(),
            vertices: source
                .functions
                .iter()
                .enumerate()
                .map(|(index, function)| Vertex::function(path, function, index as i32))
                .collect(),
        }
    }
}

impl Graph {
    pub fn annotate<'a>(&mut self, lookup: impl Fn(&std::path::Path) -> Option<&'a Source>) {
        for edge in &mut self.edges {
            if let Some(site) = &edge.site
                && let Some(source) = lookup(&site.path)
            {
                let line = source
                    .lines
                    .partition_point(|&offset| offset <= site.span.start);
                edge.line = Some(line);
                edge.column = source
                    .lines
                    .get(line.saturating_sub(1))
                    .and_then(|start| source.text.get(*start..site.span.start))
                    .map(|prefix| prefix.chars().count() + 1);
            }
        }
        for vertex in &self.vertices {
            let Some(source) = lookup(&vertex.site.path) else {
                continue;
            };
            let line = source
                .lines
                .partition_point(|&offset| offset <= vertex.site.span.start);
            let start = source
                .lines
                .get(line.saturating_sub(1))
                .copied()
                .unwrap_or(0);
            let end = if let Some(section) = self.sections.get_mut(&vertex.key) {
                section.last_line = source
                    .lines
                    .partition_point(|&offset| offset < vertex.site.span.end);
                section.search = source
                    .text
                    .get(vertex.site.span.clone())
                    .unwrap_or_default()
                    .to_lowercase();
                vertex.site.span.end
            } else {
                source
                    .lines
                    .get(line + 2)
                    .copied()
                    .unwrap_or(source.text.len())
            };
            let preview = source
                .text
                .get(start..end)
                .unwrap_or_default()
                .trim_end()
                .chars()
                .take(320)
                .collect();
            self.snippets.insert(vertex.key.clone(), (line, preview));
        }
    }

    pub fn filter(&mut self, query: &str) {
        let mut remap = vec![None; self.vertices.len()];
        let mut vertices = Vec::new();
        for (id, vertex) in self.vertices.drain(..).enumerate() {
            let matches = query.split_whitespace().all(|word| {
                if let Some(file) = word.strip_prefix("file:") {
                    vertex
                        .site
                        .path
                        .to_string_lossy()
                        .to_lowercase()
                        .contains(file)
                } else if let Some(namespace) = word.strip_prefix("ns:") {
                    let prefix = format!("{namespace}::");
                    vertex.title.to_lowercase().contains(&prefix)
                        || vertex.detail.to_lowercase().contains(&prefix)
                        || self
                            .sections
                            .get(&vertex.key)
                            .is_some_and(|section| section.search.contains(&prefix))
                } else {
                    vertex.title.to_lowercase().contains(word)
                        || vertex.detail.to_lowercase().contains(word)
                        || self
                            .callback_labels
                            .get(&vertex.key)
                            .is_some_and(|value| value.to_lowercase().contains(word))
                        || self
                            .sections
                            .get(&vertex.key)
                            .is_some_and(|section| section.search.contains(word))
                }
            });
            if matches {
                remap[id] = Some(vertices.len());
                vertices.push(vertex);
            }
        }
        self.root = self.root.and_then(|id| remap[id]);
        self.vertices = vertices;
        self.edges.retain_mut(|edge| {
            if let (Some(from), Some(to)) = (remap[edge.from], remap[edge.to]) {
                edge.from = from;
                edge.to = to;
                true
            } else {
                false
            }
        });
        let mut ranks: Vec<_> = self.vertices.iter().map(|vertex| vertex.rank).collect();
        ranks.sort_unstable();
        ranks.dedup();
        for vertex in &mut self.vertices {
            vertex.rank = ranks.partition_point(|rank| *rank < vertex.rank) as i32;
        }
    }
}
