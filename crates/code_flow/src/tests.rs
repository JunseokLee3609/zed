use super::*;
use analysis::{Kind, Site};
use calls::{Index, Semantic};
use std::time::Instant;
use tree_sitter::{Parser, Tree};

pub(super) fn parse(text: &str) -> (Source, Tree) {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_cpp::LANGUAGE.into())
        .expect("C++ grammar");
    let tree = parser.parse(text, None).expect("C++ tree");
    (Source::parse(tree.root_node(), text.into()), tree)
}

#[test]
fn legacy_modes_keep_dock_and_follow_settings() -> anyhow::Result<()> {
    for (stored, expected) in [
        ("Functions", Mode::Flow),
        ("File", Mode::Flow),
        ("Workspace", Mode::Flow),
        ("Flow", Mode::Flow),
        ("Calls", Mode::Flow),
        ("Control", Mode::Flow),
        ("Data", Mode::Data),
        ("Dependencies", Mode::Dependencies),
    ] {
        let settings: Preferences = serde_json::from_value(serde_json::json!({
            "mode": stored, "structure": false, "dock": "left", "follow": false, "depth": 3
        }))?;
        assert!(settings.mode == expected);
        assert_eq!(settings.dock, "left");
        assert!(!settings.follow);
        assert_eq!(settings.depth, 3);
        assert!(settings.pin_view);
        let saved = serde_json::to_value(settings)?;
        assert_eq!(saved.get("mode"), Some(&serde_json::to_value(expected)?));
        assert!(saved.get("structure").is_none());
    }
    Ok(())
}

#[test]
fn expanded_flow_connects_a_caller_and_the_executing_statement() {
    let mut index = Index::default();
    let path = PathBuf::from("main.cpp");
    let source = Arc::new(
        parse("int run(int x){if(x < 0) return 0; return adjust(x);} int main(){return run(5);}").0,
    );
    let key = analysis::Vertex::function_key(&path, &source.functions[0]);
    index.update(path.clone(), source);
    index.update(
        "ops.cpp".into(),
        Arc::new(parse("int adjust(int x){return x;}").0),
    );
    let graph = index.graph(
        calls::Symbol {
            path: path.clone(),
            index: 0,
        },
        &Semantic::default(),
        &Preferences::default(),
        &HashSet::from_iter([key]),
    );
    let root = graph.root.expect("active function");
    assert_eq!(graph.vertices[root].title, "run");
    assert!(
        graph
            .edges
            .iter()
            .any(|edge| edge.to == root && graph.vertices[edge.from].title == "main")
    );
    assert!(graph.edges.iter().any(|edge| edge.label == "True"));
    let calls: Vec<_> = graph
        .edges
        .iter()
        .filter(|edge| graph.vertices[edge.to].title == "adjust")
        .collect();
    assert_eq!(calls.len(), 1);
    let origin = &graph.vertices[calls[0].from];
    assert_eq!(origin.title, "return adjust(x);");
    let site = calls[0].site.as_ref().expect("call site");
    assert_eq!(site.path, path);
    assert!(origin.site.span.contains(&site.span.start));
}

#[test]
fn all_functions_is_independent_of_cursor_and_call_depth() {
    let text = r#"// header
int idle() { return 0; }
int helper(int x) { return x; }
void run() {
    auto task = [] { stream.Filter([](int x) { return helper(x); }); };
    task();
}
"#;
    let source = Arc::new(parse(text).0);
    assert_eq!(source.functions.len(), 5);
    assert_eq!(source.lambda_count, 2);
    let mut index = Index::default();
    let path = PathBuf::from("project.cpp");
    index.update(path.clone(), source.clone());
    index.update("other.cpp".into(), Arc::new(parse("void unrelated() {}").0));
    let task = source
        .functions
        .iter()
        .find(|f| f.name.ends_with("::task"))
        .expect("named lambda");
    for offset in [
        0,
        task.span.start,
        text.find("return helper").expect("callback"),
        text.len(),
    ] {
        for open in [false, true] {
            let mut expanded = HashSet::default();
            if open {
                expanded.insert(analysis::Vertex::function_key(&path, task));
            }
            let graph = index.all_functions(
                &Site {
                    path: path.clone(),
                    span: offset..offset,
                },
                &Semantic::default(),
                &Preferences::default(),
                &expanded,
            );
            assert_eq!(graph.overview, !open);
            let names = graph
                .vertices
                .iter()
                .filter(|node| node.kind == Kind::Function)
                .map(|node| &node.site.span)
                .collect::<Vec<_>>();
            assert_eq!(
                names,
                source
                    .functions
                    .iter()
                    .map(|f| &f.name_range)
                    .collect::<Vec<_>>()
            );
            assert_eq!(
                graph
                    .edges
                    .iter()
                    .filter(|edge| edge.site.is_some())
                    .count(),
                3
            );
            assert!(
                graph
                    .edges
                    .iter()
                    .all(|edge| edge.from != 0 && edge.to != 0)
            );
            assert_eq!(
                graph.root.map(|id| &graph.vertices[id].site.span),
                source.at(offset).map(|f| &f.name_range)
            );
        }
    }
}

#[test]
fn callback_in_a_named_lambda_has_its_own_site_and_callers() {
    let text = r#"static bool accept(double x) { return normalize(x) > 0; }
void run() {
    auto book = [&](int id) { stream.Filter(accept, {"x"}); };
    book(1);
    book(2);
}
void unrelated() { normalize(1.); }
void shadow(int accept) { stream.Filter(accept); }
void unused() {}
"#;
    let path = PathBuf::from("analysis.cpp");
    let mut index = Index::default();
    index.update(path.clone(), Arc::new(parse(text).0));
    index.update(
        "other.cpp".into(),
        Arc::new(parse("static bool accept(double x) { return true; }").0),
    );
    index.update(
        "math.hpp".into(),
        Arc::new(parse("double normalize(double x) { return x; }").0),
    );
    let root = calls::Symbol {
        path: path.clone(),
        index: 0,
    };
    let mut graph = index.graph(
        root,
        &Semantic::default(),
        &Preferences {
            depth: 2,
            ..Default::default()
        },
        &HashSet::default(),
    );
    graph.annotate(|path| index.files.get(path).map(Arc::as_ref));
    let callback = graph
        .edges
        .iter()
        .find(|edge| edge.label == "Passed to Filter")
        .expect("callback argument");
    assert_eq!(callback.line, Some(3));
    assert_eq!(
        &text[callback.site.as_ref().expect("location").span.clone()],
        "accept"
    );
    assert_eq!(graph.vertices[callback.from].title, "run::book");
    assert_eq!(graph.vertices[callback.to].title, "accept");
    assert_eq!(graph.vertices.len(), 4);
    assert_eq!(graph.edges.len(), 4);
    assert!(
        graph
            .edges
            .iter()
            .all(|edge| graph.vertices[edge.from].rank < graph.vertices[edge.to].rank)
    );
    let lines = graph
        .edges
        .iter()
        .filter(|edge| edge.to == callback.from)
        .filter_map(|edge| edge.line)
        .collect::<Vec<_>>();
    assert_eq!(lines, [4, 5]);
    let all = index.file_graph(&Site { path, span: 12..12 }, &Semantic::default(), false);
    assert_eq!(all.vertices.len(), 6);
    assert!(all.vertices.iter().any(|node| node.title == "unused"));
    assert_eq!(all.edges.len(), 3);
}

#[test]
fn function_arguments_are_not_zero_argument_calls_or_ordinary_values() {
    let text = r#"namespace n {void work(int x) {} void ambiguous() {} void ambiguous(int x) {} }
void run() {
    subscribe(&n::work);
    subscribe(n::ambiguous);
    subscribe([](int x) { n::work(x); });
    int input = 0;
    subscribe(input);
}
void input() {}
"#;
    let path = PathBuf::from("callbacks.cpp");
    let mut index = Index::default();
    index.update(path.clone(), Arc::new(parse(text).0));
    let site = Site {
        path: path.clone(),
        span: text.find("run()").expect("run")..text.len(),
    };
    let named = index.file_graph(&site, &Semantic::default(), false);
    let all = index.file_graph(&site, &Semantic::default(), true);
    assert_eq!(named.edges.len(), 1);
    assert_eq!(named.edges[0].label, "Passed to subscribe");
    assert_eq!(named.vertices[named.edges[0].to].title, "n::work");
    assert_eq!(all.vertices.len(), named.vertices.len() + 1);
    assert_eq!(all.edges.len(), 3);
    let caller = index.locate(&site).expect("run");
    let reference = index
        .function(&caller)
        .calls
        .iter()
        .find(|call| call.name == "n::ambiguous")
        .expect("overloaded name");
    let mut semantic = Semantic::default();
    semantic.targets.insert(
        index.call_site(&caller, reference),
        Site {
            path: path.clone(),
            span: index.files[&path].functions[2].name_range.clone(),
        },
    );
    let resolved = index.file_graph(&site, &semantic, false);
    assert!(
        resolved
            .edges
            .iter()
            .any(|edge| !edge.uncertain && edge.to == 2 && edge.label == "Passed to subscribe")
    );
}

#[test]
fn workspace_only_shows_folders_and_parent_child_edges() {
    let root = PathBuf::from("analysis");
    let mut map = workspace_map::WorkspaceMap::default();
    map.roots.push(root.clone());
    for folder in ["src", "src/central", "src/central/macros", "docs", "empty"] {
        map.add_folder(root.join(folder));
    }
    let collapsed = map.graph();
    assert_eq!(collapsed.vertices.len(), 4);
    assert!(!map.is_open(&root.join("empty")));
    map.set_open(root.join("src"), true);
    map.set_open(root.join("src/central"), true);
    let expanded = map.graph();
    assert_eq!(expanded.vertices.len(), 6);
    assert!(
        expanded
            .vertices
            .iter()
            .all(|vertex| vertex.kind == Kind::Folder)
    );
    assert_eq!(expanded.edges.len(), 5);
    for edge in &expanded.edges {
        let from = &expanded.vertices[edge.from];
        let to = &expanded.vertices[edge.to];
        assert_eq!(edge.label, "Contains");
        assert!(edge.site.is_none());
        assert_eq!(from.rank + 1, to.rank);
        assert_eq!(to.site.path.parent(), Some(from.site.path.as_path()));
    }
    map.collapse();
    assert_eq!(map.graph().vertices.len(), 1);
    map.set_open(root, true);
    assert_eq!(map.graph().vertices.len(), 4);
}

#[test]
fn recursive_cross_file_calls_keep_both_directions_in_flow() {
    let mut index = Index::default();
    for (file, code) in [
        ("src/first.cpp", "void first(){second();}"),
        ("lib/second.cpp", "void second(){first();}"),
    ] {
        index.update(file.into(), Arc::new(parse(code).0));
    }
    let graph = index.graph(
        calls::Symbol {
            path: "src/first.cpp".into(),
            index: 0,
        },
        &Semantic::default(),
        &Preferences::default(),
        &HashSet::default(),
    );
    assert_eq!(graph.vertices.len(), 2);
    assert_eq!(graph.edges.len(), 2);
    let first = &graph.edges[0];
    let second = &graph.edges[1];
    assert_eq!((first.from, first.to), (second.to, second.from));
    assert!(graph.edges.iter().all(|edge| edge.site.is_some()));
}

#[test]
fn collapsed_statements_keep_sites_search_and_local_expansion() {
    let text = r#"int calculate(int x) {
    int value = x + 1;
    auto a = adjust(value);
    auto b = adjust(a);
    if (b < 0) return -1;
    b += 1; b *= 2;
    return b;
}
int adjust(int x) { return x; }"#;
    let source = Arc::new(parse(text).0);
    let path = PathBuf::from("example.cpp");
    let key = analysis::Vertex::function_key(&path, &source.functions[0]);
    let mut index = Index::default();
    index.update(path.clone(), source.clone());
    let draw = |expanded: &HashSet<String>| {
        let mut graph = index.graph(
            calls::Symbol {
                path: path.clone(),
                index: 0,
            },
            &Semantic::default(),
            &Preferences::default(),
            expanded,
        );
        graph.annotate(|_| Some(&source));
        graph
    };
    let mut expanded = HashSet::from_iter([key]);
    let mut graph = draw(&expanded);
    assert_eq!(graph.sections.len(), 2);
    let first = graph
        .vertices
        .iter()
        .position(|node| node.title == "adjust() ×2")
        .expect("two calls");
    let node = &graph.vertices[first];
    assert_eq!(graph.snippets[&node.key].0, 2);
    assert_eq!(graph.sections[&node.key].last_line, 4);
    assert_eq!(graph.sections[&node.key].summary, "value, a, b");
    let sites = graph
        .edges
        .iter()
        .filter(|edge| edge.from == first && edge.site.is_some())
        .collect::<Vec<_>>();
    assert_eq!(sites.len(), 2);
    assert_ne!(sites[0].line, sites[1].line);
    assert!(sites.iter().all(|edge| {
        node.site
            .span
            .contains(&edge.site.as_ref().expect("site").span.start)
    }));
    expanded.insert(node.key.clone());
    let detail = draw(&expanded);
    assert_eq!(detail.vertices.len(), graph.vertices.len() + 2);
    assert_eq!(detail.sections[&node.key].last_line, 2);
    for edge in detail.edges.iter().filter(|edge| edge.site.is_some()) {
        assert_eq!(
            Some(detail.snippets[&detail.vertices[edge.from].key].0),
            edge.line
        );
    }
    graph.filter("x + 1");
    assert_eq!(graph.vertices.len(), 1);
}

#[test]
fn the_active_end_of_a_selection_determines_the_current_function_and_check() {
    let text = "int one() { return 1; }\nbool two(int x) {\n    return first(x) || second(x);\n}\n";
    let (source, _) = parse(text);
    let second = text.find("second(x)").expect("last operand");
    let range = text.find("one").expect("first function")..second + "second(x)".len();
    let head = source.selection_offset(&range, false);
    let tail = source.selection_offset(&range, true);
    assert_eq!(source.at(head).expect("forward").name, "two");
    assert_eq!(source.at(tail).expect("backward").name, "one");
    assert_eq!(head, range.end - 1);
    assert_eq!(tail, range.start);
    let through_newline = 0..source.lines[1];
    assert_eq!(
        source.selection_offset(&through_newline, false),
        source.lines[1] - 2
    );
    let indent = source.lines[2]..range.end;
    assert_eq!(source.selection_offset(&indent, true), source.lines[2] + 4);
    let (unicode, _) = parse("int main() { int 값 = 5; }");
    let name = unicode.text.find('값').expect("identifier");
    assert_eq!(
        unicode.selection_offset(&(0..name + '값'.len_utf8()), false),
        name
    );
}

#[test]
fn cursor_locates_folded_statements_and_individual_checks_on_the_same_line() {
    let text = "bool test(int x) {\n    int a = x;\n    a += 1;\n    if (a < 0) return false;\n    int b = a;\n    a += 1;   \n    return ok(a) || ok(b) || ok(x);\n}\n";
    let (source, _) = parse(text);
    let function = &source.functions[0];
    let path = std::path::Path::new("checks.cpp");
    let parent = analysis::Vertex::function_key(path, function);
    let section = |offset| {
        let position = source.cursor_offset(offset);
        function
            .body
            .section_at(&parent, position - function.span.start)
    };
    let first = section(source.lines[1]).expect("first declaration");
    let second = section(source.lines[4]).expect("second declaration");
    assert_ne!(first, second);
    assert_eq!(section(source.lines[2]), Some(first));
    assert_eq!(section(source.lines[6] - 1), Some(second));
    assert_eq!(section(source.lines[3]), None);
    assert_eq!(source.cursor_offset(text.len()), text.len());
    assert_eq!(source.cursor_offset(source.lines[5]), source.lines[5] + 4);
    for name in ["ok(a)", "ok(b)", "ok(x)"] {
        let offset = text.find(name).expect("operand");
        let key = section(offset).expect("expandable test");
        let mut graph = Graph::overview(path, &source);
        graph.expand(0, function, &HashSet::from_iter([key]));
        let mut matches = graph
            .vertices
            .iter()
            .filter(|node| node.site.span.contains(&offset));
        assert_eq!(matches.next().map(|node| node.title.as_str()), Some(name));
        assert!(matches.next().is_none());
    }
}

#[test]
fn long_initializer_preserves_the_source_and_does_not_hide_calls() {
    let text = r#"void run() {
        const std::array<std::string, 3> labels = {{"before", "middle", "after"}};
        if (labels.empty()) return;
        const std::array<int, 3> numbers = {first(), second(), third()};
    }"#;
    let (source, _) = parse(text);
    let path = std::path::Path::new("table.cpp");
    let mut graph = Graph::overview(path, &source);
    graph.expand(0, &source.functions[0], &HashSet::default());
    graph.annotate(|_| Some(&source));
    let (key, section) = graph.sections.iter().next().expect("folded list");
    assert_eq!(graph.sections.len(), 1);
    assert_eq!(section.summary, "3 initializers");
    let key = key.clone();
    graph.filter("middle");
    assert_eq!(graph.vertices.len(), 1);
    assert_eq!(graph.vertices[0].title, "labels = {…}");
    let mut detail = Graph::overview(path, &source);
    detail.expand(0, &source.functions[0], &HashSet::from_iter([key]));
    assert!(
        detail
            .vertices
            .iter()
            .any(|vertex| vertex.title.contains("middle"))
    );
    assert!(
        detail
            .vertices
            .iter()
            .any(|vertex| vertex.title.contains("third()"))
    );
}

#[test]
fn expanding_boolean_expressions_keeps_short_circuit_paths() {
    let (source, _) =
        parse("bool f(){ if(a() && (b() || c())) return true; return x() || y() || z(); }");
    let path = std::path::Path::new("logic.cpp");
    let mut summary = Graph::overview(path, &source);
    summary.expand(0, &source.functions[0], &HashSet::default());
    let expanded = summary.sections.keys().cloned().collect::<HashSet<_>>();
    assert_eq!(expanded.len(), 2);
    let mut detail = Graph::overview(path, &source);
    detail.expand(0, &source.functions[0], &expanded);
    detail.arrange();
    let reaches = |from: &str, label: &str, to: &str| {
        detail.edges.iter().any(|edge| {
            detail.vertices[edge.from].title == from
                && edge.label == label
                && detail.vertices[edge.to].title == to
        })
    };
    assert!(reaches("a()", "False", "x()"));
    assert!(reaches("a()", "True", "b()"));
    assert!(reaches("b()", "True", "return true;"));
    assert!(reaches("b()", "False", "c()"));
    assert!(reaches("c()", "False", "x()"));
    assert!(reaches("x()", "True", "return"));
    assert!(reaches("x()", "False", "y()"));
    assert!(reaches("y()", "False", "z()"));
    assert!(reaches("z()", "", "return"));
    for vertex in detail.vertices.iter().skip(1) {
        assert_eq!(&source.text[vertex.site.span.clone()], vertex.title);
    }
}

#[test]
fn lambda_labels_use_the_call_site_and_refresh_when_only_the_argument_changes() {
    let original = r#"void run(){ register_action("low", []{ return check(); }); filter([](int v) { return v > 0; }); }"#;
    let (before, _) = parse(original);
    let (edited, tree) = parse(&original.replace("low", "new"));
    let offset = original.find("low").expect("argument");
    let after = Source::update(
        tree.root_node(),
        edited.text,
        Some(&before),
        std::slice::from_ref(&(offset..offset + 3)),
    );
    assert_eq!(before.functions[1].callback_label.as_deref(), Some("low"));
    assert_eq!(after.functions[1].callback_label.as_deref(), Some("new"));
    assert_eq!(after.functions[2].callback_label.as_deref(), Some("v > 0"));
    let (events, _) = parse("void f() { on_tick(interval, [] { update(); }); }");
    assert_eq!(
        events.functions[1].callback_label.as_deref(),
        Some("update()")
    );
}

#[test]
fn statements_never_fold_across_joins_exception_paths_or_loop_transitions() {
    let (source, _) = parse(
        r#"void run(bool test) {
        if (test) { first(); second(); }
        shared(); next();
        for (int i=0; i<5; ++i) { if (test) continue; read(); write(); }
        try { load(); save(); } catch (...) { failed(); }
    }"#,
    );
    let mut graph = Graph::overview(std::path::Path::new("run.cpp"), &source);
    graph.expand(0, &source.functions[0], &HashSet::default());
    assert_eq!(graph.sections.len(), 3);
    let reaches = |from: &str, to: &str| {
        graph.edges.iter().any(|edge| {
            graph.vertices[edge.from].title == from && graph.vertices[edge.to].title == to
        })
    };
    assert!(reaches("first() · second()", "shared() · next()"));
    assert!(reaches("if (test)", "shared() · next()"));
    assert!(reaches("continue;", "for i<5"));
    assert!(reaches("read() · write()", "for i<5"));
    assert!(reaches("load();", "Exception"));
    assert!(reaches("save();", "Exception"));
    assert!(graph.edges.iter().all(|edge| edge.from != edge.to));
}

#[test]
fn loop_edges_and_early_exits() {
    let (source, _) =
        parse("int f(int n){for(int i=0;i<n;++i){if(i==2)continue; if(i==4)break;} return n;}");
    let flow = &source.functions[0].body;
    let reaches = |from: &str, to: &str| {
        flow.links
            .iter()
            .any(|(a, b, _)| flow.blocks[*a].title == from && flow.blocks[*b].title == to)
    };
    assert!(reaches("continue;", "++i"));
    assert!(reaches("++i", "for i<n"));
    assert!(reaches("break;", "return n;"));
    assert!(reaches("return n;", "Exit"));
    assert_eq!(
        flow.links
            .iter()
            .filter(|(_, _, label)| label == "False")
            .count(),
        3
    );
}

#[test]
fn switch_goto_range_and_exception_paths() {
    let (source, _) = parse(
        "void run(int n){try { for(auto x: values) { switch(x) {case 1: continue; default: goto done;} } do { work(); } while(n--); } catch(...) { return; } done: return; }",
    );
    let flow = &source.functions[0].body;
    for label in ["Throws?", "goto", "default", "1", "catch (...)"] {
        assert!(
            flow.links.iter().any(|(_, _, value)| value == label),
            "{label}: {flow:?}"
        );
    }
    assert_eq!(
        flow.blocks
            .iter()
            .filter(|block| block.kind == Kind::Loop)
            .count(),
        2
    );
}

#[test]
fn cross_file_overloads_recursion_and_removal() {
    let mut index = Index::default();
    index.update("header.hpp".into(),Arc::new(parse("namespace fit { inline int scale(int n){return n;} inline double scale(double x){return x;} }").0));
    index.update(
        "macro.C".into(),
        Arc::new(parse("int run(){return fit::scale(2)+run();} int main(){return run();}").0),
    );
    let root = index
        .locate(&Site {
            path: "macro.C".into(),
            span: 5..5,
        })
        .expect("function");
    let graph = index.graph(
        root.clone(),
        &Semantic::default(),
        &Preferences::default(),
        &HashSet::default(),
    );
    assert_eq!(graph.edges.len(), 3);
    assert!(graph.edges.iter().any(|edge| edge.from == edge.to));
    assert!(
        graph
            .vertices
            .iter()
            .any(|node| node.detail.contains("scale(int"))
    );
    assert!(
        !graph
            .vertices
            .iter()
            .any(|node| node.detail.contains("scale(double"))
    );
    index.remove(std::path::Path::new("header.hpp"));
    assert_eq!(
        index
            .graph(
                root,
                &Semantic::default(),
                &Preferences::default(),
                &HashSet::default()
            )
            .edges
            .len(),
        2
    );
}

#[test]
fn data_flow_merges_definitions_and_tracks_dependencies() {
    let mut index = Index::default();
    let (source, tree) = parse(
        "#include \"base.h\"\nclass Fit: public Base {}; int fit(int x){int y=0; if(x) y=x; return y;}",
    );
    index.update("fit.cpp".into(), Arc::new(source));
    index.update("base.h".into(), Arc::new(parse("class Base {};").0));
    let root = calls::Symbol {
        path: "fit.cpp".into(),
        index: 0,
    };
    let graph = index.data(&root, tree.root_node(), &Semantic::default());
    assert_eq!(
        graph
            .edges
            .iter()
            .filter(|edge| edge.label == "y" && graph.vertices[edge.to].title == "return y;")
            .count(),
        2
    );
    let graph = index.dependencies(&root.path, &Preferences::default());
    assert!(graph.edges.iter().any(|edge| edge.label == "Inherits"));
    assert!(graph.edges.iter().any(|edge| edge.label == "#include"));
}

#[test]
fn unchanged_functions_keep_their_analysis_when_an_edit_shifts_offsets() {
    let (old, _) = parse("int a(){return 1;} void b(){a();}");
    let (new, tree) = parse("int a(){return 123;} void b(){a();}");
    let updated = Source::update(
        tree.root_node(),
        new.text,
        Some(&old),
        std::slice::from_ref(&(15..18)),
    );
    assert!(Arc::ptr_eq(
        &old.functions[1].body,
        &updated.functions[1].body
    ));
    assert!(!Arc::ptr_eq(
        &old.functions[0].body,
        &updated.functions[0].body
    ));
    assert_eq!(
        old.functions[1].span.start + 2,
        updated.functions[1].span.start
    );
}

#[test]
#[ignore = "manual performance measurement"]
fn large_translation_unit() {
    let text: String = (0..2000)
        .map(|i| format!("int f{i}(int x){{ if(x>0) return g(x); return 0; }}\n"))
        .collect();
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_cpp::LANGUAGE.into())
        .expect("C++ grammar");
    let mut tree = parser.parse(&text, None).expect("tree");
    let start = Instant::now();
    let old = Source::parse(tree.root_node(), text.clone().into());
    let initial = start.elapsed();
    let offset = text.find("x>0").expect("condition") + 2;
    let mut new = text;
    new.replace_range(offset..offset + 1, "2");
    tree.edit(&tree_sitter::InputEdit {
        start_byte: offset,
        old_end_byte: offset + 1,
        new_end_byte: offset + 1,
        start_position: tree_sitter::Point::new(0, offset),
        old_end_position: tree_sitter::Point::new(0, offset + 1),
        new_end_position: tree_sitter::Point::new(0, offset + 1),
    });
    let tree = parser.parse(&new, Some(&tree)).expect("incremental parse");
    let start = Instant::now();
    let updated = Source::update(
        tree.root_node(),
        new.into(),
        Some(&old),
        std::slice::from_ref(&(offset..offset + 1)),
    );
    let incremental = start.elapsed();
    let reused = old
        .functions
        .iter()
        .zip(&updated.functions)
        .filter(|(a, b)| Arc::ptr_eq(&a.body, &b.body))
        .count();
    assert_eq!(reused, 1999);
    eprintln!(
        "2,000 functions after parsing, first {initial:?}, single edit {incremental:?}, reused {reused}"
    );
}

#[test]
fn short_labels_keep_namespaces_overloads_and_separate_files_distinct() {
    let mut index = Index::default();
    let mut graph = Graph::default();
    for (file, code) in [
        (
            "repo/library.cpp",
            "namespace processor { struct Reader { void read(int n){} void read(double n){} void close(){} }; } namespace stream { void read(){} }",
        ),
        ("repo/first/src/util.c", "static int helper(){return 1;}"),
        ("repo/second/src/util.c", "static int helper(){return 2;}"),
    ] {
        let path = PathBuf::from(file);
        index.update(path.clone(), Arc::new(parse(code).0));
        for function in &index.files[&path].functions {
            graph.add_function(&path, function);
        }
    }
    graph.annotate(|path| index.files.get(path).map(Arc::as_ref));
    let contexts = view::symbol_contexts(&graph);
    let labels: HashSet<_> = graph
        .vertices
        .iter()
        .enumerate()
        .filter(|(_, vertex)| vertex.kind == Kind::Function)
        .map(|(index, vertex)| {
            (
                vertex.display_name(),
                contexts.get(&index).map(String::as_str),
            )
        })
        .collect();
    assert_eq!(labels.len(), 6);
    assert!(labels.contains(&("read", Some("processor::Reader  (int n)"))));
    assert!(labels.contains(&("read", Some("processor::Reader  (double n)"))));
    assert!(labels.contains(&("read", Some("stream"))));
    assert!(labels.contains(&("close", None)));
    assert!(labels.contains(&("helper", Some("first/src/util.c:1"))));
    assert!(labels.contains(&("helper", Some("second/src/util.c:1"))));
    let mut filtered = graph;
    filtered.filter("ns:stream");
    let matches: Vec<_> = filtered
        .vertices
        .iter()
        .filter(|vertex| vertex.kind == Kind::Function)
        .map(|vertex| vertex.title.as_str())
        .collect();
    assert_eq!(matches, ["stream::read"]);
    assert!(view::symbol_contexts(&filtered).is_empty());
}

#[test]
fn repeated_cross_file_call_sites_survive_reindexing() {
    let mut index = Index::default();
    let driver = PathBuf::from("analysis/run/main.cpp");
    let library = PathBuf::from("analysis/fit/model.cpp");
    index.update(
        driver.clone(),
        Arc::new(parse("int main(){return fit::run(1)+fit::run(2);}").0),
    );
    let render = |index: &Index| {
        index.graph(
            calls::Symbol {
                path: driver.clone(),
                index: 0,
            },
            &Semantic::default(),
            &Preferences::default(),
            &HashSet::default(),
        )
    };
    for body in ["return n;", "return 2*n;"] {
        index.update(
            library.clone(),
            Arc::new(parse(&format!("namespace fit{{int run(int n){{{body}}}}}")).0),
        );
        let graph = render(&index);
        assert_eq!(graph.edges.len(), 2);
        assert_eq!(graph.vertices.len(), 2);
        assert_ne!(graph.edges[0].site, graph.edges[1].site);
        for edge in graph.edges {
            assert_eq!(graph.vertices[edge.from].title, "main");
            assert_eq!(graph.vertices[edge.to].title, "fit::run");
            assert_eq!(edge.site.expect("call site").path, driver);
        }
        index.remove(&library);
        assert!(render(&index).edges.is_empty());
    }
    index.update(
        library,
        Arc::new(parse("namespace fit{int run(int n){return n;}}").0),
    );
    index.update(driver.clone(), Arc::new(parse("int main(){return 0;}").0));
    assert!(render(&index).edges.is_empty());
}

fn data_graph(text: &str) -> Graph {
    let (source, tree) = parse(text);
    let mut index = Index::default();
    let root = calls::Symbol {
        path: "fit.C".into(),
        index: source
            .functions
            .iter()
            .position(|function| function.name == "run")
            .expect("run"),
    };
    index.update(root.path.clone(), Arc::new(source));
    index.data(&root, tree.root_node(), &Semantic::default())
}

#[test]
fn repeated_calls_share_a_data_node_but_keep_both_sites() {
    let graph = data_graph("int fit(int n){return n;} int run(int x){int y=fit(x);return fit(y);}");
    assert_eq!(
        graph
            .vertices
            .iter()
            .filter(|node| node.title == "fit")
            .count(),
        1
    );
    let sites: HashSet<_> = graph
        .edges
        .iter()
        .filter(|edge| edge.label == "Argument")
        .filter_map(|edge| edge.site.as_ref())
        .collect();
    assert_eq!(sites.len(), 2);
}

#[test]
fn shadowed_variables_do_not_escape_blocks() {
    let graph = data_graph("int run(int x){int y=x; {int y=42; sink(y);}return y;}");
    let origins: Vec<_> = graph
        .edges
        .iter()
        .filter(|edge| edge.label == "y" && graph.vertices[edge.to].title == "return y;")
        .map(|edge| graph.vertices[edge.from].title.as_str())
        .collect();
    assert_eq!(origins, ["int y=x;"]);
}

#[test]
fn reference_parameters_and_writes_reach_return() {
    let graph = data_graph("int run(int &x){int &r=x; r=5; return x;}");
    assert!(
        graph
            .edges
            .iter()
            .any(|edge| graph.vertices[edge.from].title == "int &x" && edge.label == "x")
    );
    assert!(
        graph
            .edges
            .iter()
            .any(|edge| graph.vertices[edge.from].title == "r=5;"
                && graph.vertices[edge.to].title == "return x;"
                && edge.uncertain)
    );
}

#[test]
fn independent_library_filters_and_dependency_depth() {
    let mut index = Index::default();
    let path = PathBuf::from("project/main.cpp");
    let source = parse(
        r#"#include "first.h"
#include <vector>
#include <vendor/api.hpp>
int run(int x) { return std::abs(x) + vendor::read(x); }"#,
    )
    .0;
    index.update(path.clone(), Arc::new(source));
    index.update(
        "project/first.h".into(),
        Arc::new(parse("#include \"second.h\"").0),
    );
    index.update(
        "project/second.h".into(),
        Arc::new(parse("struct Record {};").0),
    );
    let root = calls::Symbol {
        path: path.clone(),
        index: 0,
    };
    for external in [true, false] {
        for standard in [true, false] {
            let options = Preferences {
                external,
                standard,
                ..Default::default()
            };
            let graph = index.graph(
                root.clone(),
                &Semantic::default(),
                &options,
                &HashSet::default(),
            );
            let calls = |name| graph.vertices.iter().any(|node| node.title == name);
            assert_eq!(calls("std::abs"), standard);
            assert_eq!(calls("vendor::read"), external);
            let graph = index.dependencies(&path, &options);
            let includes = |name| graph.vertices.iter().any(|node| node.title == name);
            assert_eq!(includes("vector"), standard);
            assert_eq!(includes("vendor/api.hpp"), external);
            assert!(includes("first.h"));
            assert!(!includes("second.h"));
        }
    }
    let deep = index.dependencies(
        &path,
        &Preferences {
            depth: 2,
            ..Default::default()
        },
    );
    assert!(deep.vertices.iter().any(|node| node.title == "second.h"));
}

#[test]
fn relative_include_resolves_even_with_duplicate_basenames() {
    let mut index = Index::default();
    let main = PathBuf::from("repo/src/run.cpp");
    index.update(
        main.clone(),
        Arc::new(parse("#include \"../include/fit.hpp\"\n").0),
    );
    for header in ["repo/include/fit.hpp", "repo/other/fit.hpp"] {
        index.update(header.into(), Arc::new(parse("struct Fit{};").0));
    }
    let graph = index.dependencies(&main, &Preferences::default());
    assert!(graph.edges.iter().any(|edge| edge.label == "#include"
        && !edge.uncertain
        && graph.vertices[edge.to].site.path == std::path::Path::new("repo/include/fit.hpp")));
}

#[test]
fn external_definition_takes_priority_over_a_local_namesake() {
    let mut index = Index::default();
    let root = calls::Symbol {
        path: "project/fit.cpp".into(),
        index: 1,
    };
    index.update(
        root.path.clone(),
        Arc::new(parse("void eval(int){} void run(){eval(2);}").0),
    );
    let call = &index.function(&root).calls[0];
    let mut semantic = Semantic::default();
    semantic.targets.insert(
        index.call_site(&root, call),
        Site {
            path: "/sdk/fit.hpp".into(),
            span: 10..14,
        },
    );
    assert!(index.resolve(&root, call, &semantic).is_none());
    let options = Preferences {
        external: true,
        ..Preferences::default()
    };
    let graph = index.graph(root, &semantic, &options, &HashSet::default());
    assert_eq!(graph.edges.len(), 1);
    assert_eq!(graph.vertices[graph.edges[0].to].kind, Kind::External);
}

#[test]
fn direct_initialization_and_lambda_calls() {
    let (source, tree) = parse(
        "namespace lib {struct Fit{Fit(int n){} ~Fit(){}};} int run(){lib::Fit a(1);lib::Fit b{2}; auto twice=[](int n){return n*2;}; return twice(2);}",
    );
    let mut index = Index::default();
    let path = PathBuf::from("fit.C");
    index.update(path.clone(), Arc::new(source));
    let root = calls::Symbol { path, index: 2 };
    let names: Vec<_> = index
        .function(&root)
        .calls
        .iter()
        .filter_map(|call| index.resolve(&root, call, &Semantic::default()))
        .map(|(symbol, _)| index.function(&symbol).name.clone())
        .collect();
    assert_eq!(
        names,
        ["lib::Fit::Fit", "lib::Fit::Fit", "run::twice"],
        "{}",
        tree.root_node().to_sexp()
    );
}

#[test]
fn root_macros_keep_editor_offsets_and_distinguish_inline_lambdas() {
    let text = "class Event {\n ClassDefOverride(Event,1)\n};\nvoid run(){f([]{return 1;}, []{return 2;});}";
    let (source, tree) = parse(text);
    assert!(!source.incomplete);
    assert_eq!(source.functions.len(), 3);
    assert_eq!(
        text.get(source.functions[0].name_range.clone()),
        Some("run")
    );
    assert_ne!(source.functions[1].name, source.functions[2].name);
    assert_eq!(
        Source::outline(tree.root_node(), text.into())
            .functions
            .len(),
        3
    );
    let (script, _) = parse("{ int count=0; if (count) f(); }");
    assert_eq!(script.functions.len(), 1);
    assert!(
        script.functions[0]
            .body
            .blocks
            .iter()
            .any(|block| block.kind == Kind::Condition)
    );
}
