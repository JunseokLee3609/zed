use super::{
    Preferences,
    analysis::{Graph, Kind, Site, Vertex},
    calls::Index,
};
use collections::{HashMap, HashSet};
use std::{
    collections::VecDeque,
    path::{Path, PathBuf},
};

fn standard_header(name: &str) -> bool {
    const HEADERS: &str = "
        algorithm any array atomic barrier bit bitset cassert ccomplex cctype cerrno cfenv
        cfloat charconv chrono cinttypes ciso646 climits clocale cmath codecvt compare
        complex concepts condition_variable coroutine csetjmp csignal cstdalign cstdarg
        cstdbool cstddef cstdint cstdio cstdlib cstring ctgmath ctime cuchar cwchar cwctype
        deque exception execution expected filesystem flat_map flat_set format forward_list
        fstream functional future generator hazard_pointer initializer_list inplace_vector
        iomanip ios iosfwd iostream istream iterator latch limits linalg list locale map
        mdspan memory memory_resource mutex new numbers numeric optional ostream print queue
        random ranges ratio rcu regex scoped_allocator semaphore set shared_mutex simd
        source_location span spanstream sstream stack stacktrace stdexcept stdfloat stop_token
        streambuf string string_view strstream syncstream system_error text_encoding thread
        tuple type_traits typeindex typeinfo unordered_map unordered_set utility valarray
        variant vector version
        assert.h complex.h ctype.h errno.h fenv.h float.h inttypes.h iso646.h limits.h
        locale.h math.h setjmp.h signal.h stdalign.h stdarg.h stdatomic.h stdbit.h stdbool.h
        stdckdint.h stddef.h stdint.h stdio.h stdlib.h stdnoreturn.h string.h tgmath.h threads.h
        time.h uchar.h wchar.h wctype.h";
    HEADERS
        .split_ascii_whitespace()
        .any(|header| header == name)
}

#[derive(Default)]
struct Dependencies {
    graph: Graph,
    ids: HashMap<String, usize>,
}

impl Dependencies {
    fn add(&mut self, site: Site, name: &str, kind: Kind) -> usize {
        let key = format!("{:?}:{}:{}", kind, site.path.display(), name);
        if let Some(&id) = self.ids.get(&key) {
            return id;
        }
        let id = self.graph.vertices.len();
        let detail = site.path.display().to_string();
        self.graph.vertices.push(Vertex {
            key: key.clone(),
            title: name.into(),
            detail,
            site,
            kind,
            rank: 0,
        });
        self.ids.insert(key, id);
        id
    }

    fn file(&mut self, path: &Path) -> usize {
        self.add(
            Site {
                path: path.to_owned(),
                span: 0..0,
            },
            &path.file_name().unwrap_or_default().to_string_lossy(),
            Kind::File,
        )
    }
}

impl Index {
    pub fn dependencies(&self, root: &Path, preferences: &Preferences) -> Graph {
        let mut result = Dependencies::default();
        let mut pending = VecDeque::from([(root.to_owned(), 0)]);
        let mut visited = HashSet::default();
        let mut declarations = HashMap::<String, Vec<(PathBuf, usize)>>::default();
        let mut files = HashMap::default();
        let mut paths: Vec<_> = self.files.keys().collect();
        paths.sort();
        for path in paths {
            files
                .entry(path.file_name().unwrap_or_default())
                .or_insert_with(Vec::new)
                .push(path);
            for (id, decl) in self.files[path].declarations.iter().enumerate() {
                declarations
                    .entry(decl.name.clone())
                    .or_default()
                    .push((path.clone(), id));
            }
        }
        while let Some((path, depth)) = pending.pop_front() {
            if !visited.insert(path.clone()) {
                continue;
            }
            let Some(source) = self.files.get(&path) else {
                continue;
            };
            let file = result.file(&path);
            if depth == 0 {
                result.graph.root = Some(file);
            }
            for decl in &source.declarations {
                let site = Site {
                    path: path.clone(),
                    span: decl.span.clone(),
                };
                let id = result.add(site.clone(), &decl.name, decl.kind);
                let label = match decl.kind {
                    Kind::Class => "class",
                    Kind::Namespace => "namespace",
                    _ => "module",
                };
                result
                    .graph
                    .connect(file, id, label, Some(site.clone()), false);
                for base in &decl.bases {
                    let qualified = decl
                        .name
                        .rsplit_once("::")
                        .map(|(parent, _)| format!("{parent}::{base}"));
                    let candidates = qualified
                        .and_then(|name| declarations.get(&name))
                        .or_else(|| declarations.get(base));
                    if let Some(candidates) = candidates
                        && let [(target, index)] = candidates.as_slice()
                    {
                        let parent = &self.files[target].declarations[*index];
                        let base_id = result.add(
                            Site {
                                path: target.clone(),
                                span: parent.span.clone(),
                            },
                            &parent.name,
                            parent.kind,
                        );
                        result
                            .graph
                            .connect(id, base_id, "Inherits", Some(site.clone()), false);
                    } else if preferences.show_library(base) {
                        let base_id = result.add(site.clone(), base, Kind::External);
                        result
                            .graph
                            .connect(id, base_id, "Inherits", Some(site.clone()), true);
                    }
                }
            }
            if depth >= preferences.depth {
                continue;
            }
            for import in &source.imports {
                let site = Site {
                    path: path.clone(),
                    span: import.span.clone(),
                };
                let name = Path::new(&import.name);
                let mut found = false;
                if import.kind == Kind::File {
                    let relative = path.parent().unwrap_or(Path::new("")).join(name);
                    let relative = util::paths::normalize_path(&relative);
                    let direct = self.files.get_key_value(&relative).map(|(path, _)| path);
                    let matching =
                        files
                            .get(name.file_name().unwrap_or_default())
                            .and_then(|candidates| {
                                let mut matches = candidates
                                    .iter()
                                    .copied()
                                    .filter(|path| path.ends_with(name));
                                let first = matches.next()?;
                                matches.next().is_none().then_some(first)
                            });
                    if let Some(target) = direct.or(matching) {
                        let id = result.file(target);
                        result.graph.connect(
                            file,
                            id,
                            "#include",
                            Some(site.clone()),
                            direct.is_none(),
                        );
                        pending.push_back((target.clone(), depth + 1));
                        found = true;
                    }
                } else if let Some(candidates) = declarations.get(&import.name) {
                    for (target, index) in candidates {
                        let decl = &self.files[target].declarations[*index];
                        let id = result.add(
                            Site {
                                path: target.clone(),
                                span: decl.span.clone(),
                            },
                            &decl.name,
                            decl.kind,
                        );
                        let label = if import.kind == Kind::Module {
                            "import"
                        } else {
                            "using"
                        };
                        result
                            .graph
                            .connect(file, id, label, Some(site.clone()), false);
                        pending.push_back((target.clone(), depth + 1));
                        found = true;
                    }
                }
                let visible = if import.kind == Kind::File && standard_header(&import.name) {
                    preferences.standard
                } else {
                    preferences.show_library(&import.name)
                };
                if !found && visible {
                    let id = result.add(site.clone(), &import.name, Kind::External);
                    result.graph.connect(file, id, "External", Some(site), true);
                }
            }
        }
        result.graph.arrange();
        result.graph
    }
}
