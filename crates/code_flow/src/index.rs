use super::*;
use crate::{
    analysis::Site,
    calls::{Index, Semantic},
};
use std::path::Path;

#[derive(Default)]
pub(super) struct ProjectIndex {
    pub symbols: Index,
    stamps: HashMap<PathBuf, (String, u64)>,
}

impl ProjectIndex {
    pub(super) fn update_buffer(&mut self, path: &Path, source: Arc<Source>) {
        self.stamps.remove(path);
        if self
            .symbols
            .files
            .get(path)
            .is_none_or(|old| !Arc::ptr_eq(old, &source))
        {
            self.symbols.update(path.to_owned(), source);
        }
    }
}

pub fn supported(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|extension| extension.to_str()),
        Some(
            "c" | "C"
                | "cc"
                | "cpp"
                | "cxx"
                | "h"
                | "hh"
                | "hpp"
                | "hxx"
                | "H"
                | "ipp"
                | "inl"
                | "c++"
                | "cppm"
                | "ixx"
                | "ccm"
                | "cxxm"
        )
    )
}

fn parse_file(
    path: &Path,
    parser: &mut tree_sitter::Parser,
    text: Arc<str>,
    overview: bool,
) -> Option<Source> {
    let language = if path.extension().is_some_and(|extension| extension == "c") {
        tree_sitter_c::LANGUAGE
    } else {
        tree_sitter_cpp::LANGUAGE
    };
    parser.set_language(&language.into()).log_err()?;
    let tree = parser.parse(text.as_bytes(), None)?;
    Some(if overview {
        Source::outline(tree.root_node(), text)
    } else {
        Source::parse(tree.root_node(), text)
    })
}

struct IndexFile {
    path: PathBuf,
    stamp: Option<(String, u64)>,
    snapshot: Option<language::BufferSnapshot>,
}

impl IndexFile {
    fn parse(&self, parser: &mut tree_sitter::Parser) -> Option<Source> {
        let overview = self.stamp.is_some();
        let text = if let Some(snapshot) = &self.snapshot {
            let text = snapshot.text().into();
            if let Some(layer) = snapshot
                .syntax_layers()
                .find(|layer| layer.node().kind() == "translation_unit")
            {
                return Some(if overview {
                    Source::outline(layer.node(), text)
                } else {
                    Source::parse(layer.node(), text)
                });
            }
            text
        } else {
            std::fs::read_to_string(&self.path)
                .log_err()?
                .replace("\r\n", "\n")
                .into()
        };
        parse_file(&self.path, parser, text, overview)
    }
}

fn location(location: &language::Location, cx: &App) -> Option<Site> {
    let buffer = location.buffer.read(cx);
    let path = buffer.file()?.file_system_abs_path(cx)?;
    Some(Site {
        path,
        span: location.range.start.to_offset(buffer)..location.range.end.to_offset(buffer),
    })
}

impl CodeFlow {
    pub(super) fn index_project(&mut self, cx: &mut Context<Self>) {
        self.indexing = None;
        if !self.preferences.active || self.project.read(cx).is_via_collab() {
            return;
        }
        if self.preferences.mode == Mode::Workspace {
            self.load_folders(cx);
            return;
        }
        let snapshots: Vec<_> = self
            .project
            .read(cx)
            .visible_worktrees(cx)
            .map(|tree| tree.read(cx).snapshot())
            .collect();
        let open: HashMap<_, _> = self
            .project
            .read(cx)
            .opened_buffers(cx)
            .into_iter()
            .filter_map(|buffer| {
                let buffer = buffer.read(cx);
                let path = buffer.file()?.file_system_abs_path(cx)?;
                (supported(&path) && buffer.is_dirty()).then(|| (path, buffer.snapshot()))
            })
            .collect();
        let index = self.index.clone();
        let current = self.path.clone();
        let remote = self
            .project
            .read(cx)
            .is_via_remote_server()
            .then(|| self.project.clone());
        self.indexing = Some(cx.spawn(async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(120))
                .await;
            let mut pending = cx
                .background_spawn({
                    let index = index.clone();
                    async move {
                        let mut files = HashMap::default();
                        for snapshot in snapshots {
                            for entry in snapshot.files_without_symlinks(false) {
                                if entry.is_external || entry.is_fifo || entry.is_private {
                                    continue;
                                }
                                let path = snapshot.absolutize(&entry.path);
                                if supported(&path) {
                                    files.insert(path, (format!("{:?}", entry.mtime), entry.size));
                                }
                            }
                        }
                        let mut cache = index.lock();
                        let removed: Vec<_> = cache
                            .symbols
                            .files
                            .keys()
                            .filter(|path| !files.contains_key(*path) && **path != current)
                            .cloned()
                            .collect();
                        for path in removed {
                            cache.symbols.remove(&path);
                            cache.stamps.remove(&path);
                        }
                        let mut pending: Vec<_> = files
                            .into_iter()
                            .filter(|(path, stamp)| {
                                *path != current
                                    && (open.contains_key(path)
                                        || cache.stamps.get(path) != Some(stamp))
                            })
                            .map(|(path, stamp)| {
                                let snapshot = open.get(&path).cloned();
                                IndexFile {
                                    path,
                                    stamp: snapshot.is_none().then_some(stamp),
                                    snapshot,
                                }
                            })
                            .collect();
                        pending.sort_by_key(|file| file.path.parent() == current.parent());
                        pending
                    }
                })
                .await;
            if this
                .update(cx, |this, cx| {
                    this.index_remaining = pending.len();
                    this.index_progress.update(pending.len(), cx);
                })
                .is_err()
            {
                return;
            }
            let batch_size = if remote.is_some() { 4 } else { 32 };
            loop {
                let mut batch = pending.split_off(pending.len().saturating_sub(batch_size));
                if let Some(project) = &remote {
                    let requests = project.update(cx, |project, cx| {
                        batch
                            .iter_mut()
                            .filter_map(|file| {
                                if file.snapshot.is_some() {
                                    return None;
                                }
                                let path =
                                    project.project_path_for_absolute_path(&file.path, cx)?;
                                Some((file, project.open_buffer(path, cx)))
                            })
                            .collect::<Vec<_>>()
                    });
                    for (file, request) in requests {
                        if let Some(buffer) = request.await.log_err() {
                            buffer.read_with(cx, |buffer, _| {
                                if buffer.is_dirty() {
                                    file.stamp = None;
                                }
                                file.snapshot = Some(buffer.snapshot());
                            });
                        }
                    }
                    // A missing remote file must never fall back to a path on this machine.
                    batch.retain(|file| file.snapshot.is_some());
                }
                let parsed = cx
                    .background_spawn(async move {
                        let mut parser = tree_sitter::Parser::new();
                        let mut parsed = Vec::new();
                        for file in batch {
                            if let Some(source) = file.parse(&mut parser) {
                                parsed.push((file.path, file.stamp, Arc::new(source)));
                            }
                        }
                        parsed
                    })
                    .await;
                cx.background_spawn({
                    let index = index.clone();
                    async move {
                        let mut cache = index.lock();
                        for (path, disk_stamp, source) in parsed {
                            if let Some(stamp) = disk_stamp {
                                cache.stamps.insert(path.clone(), stamp);
                                cache.symbols.update(path, source);
                            } else {
                                cache.update_buffer(&path, source);
                            }
                        }
                    }
                })
                .await;
                if this
                    .update(cx, |this, cx| {
                        this.index_remaining = pending.len();
                        this.index_progress.update(pending.len(), cx);
                        if pending.len() % (batch_size * 8) < batch_size {
                            this.render_project(cx);
                        }
                        cx.notify();
                    })
                    .is_err()
                    || pending.is_empty()
                {
                    break;
                }
            }
        }));
    }

    pub(super) fn render_project(&mut self, cx: &mut Context<Self>) {
        if self.preferences.mode == Mode::Workspace {
            self.refresh_map(cx);
            return;
        }
        let Some(source) = self.source.clone() else {
            return;
        };
        let index = self.index.clone();
        let options = self.preferences.clone();
        let snapshot = self.snapshot.clone();
        let expanded = self.expanded.clone();
        let all_functions = self.all_functions;
        let semantic = self.semantic.clone();
        let expanded_paths: HashSet<_> = self
            .graph
            .vertices
            .iter()
            .filter(|node| expanded.contains(&node.key))
            .map(|node| node.site.path.clone())
            .collect();
        let site = Site {
            path: self.path.clone(),
            span: if self.selection.is_empty() {
                let offset = self.cursor_offset();
                offset..offset
            } else {
                self.selection.clone()
            },
        };
        self.rendering = Some(cx.spawn(async move |this, cx| {
            let graph = cx
                .background_spawn(async move {
                    let mut cache = index.lock();
                    for path in expanded_paths {
                        if let Some(source) = cache
                            .symbols
                            .files
                            .get(&path)
                            .filter(|source| source.outline_only)
                            && let Some(full) = parse_file(
                                &path,
                                &mut tree_sitter::Parser::new(),
                                source.text.clone(),
                                false,
                            )
                        {
                            cache.symbols.update(path, Arc::new(full));
                        }
                    }
                    cache.update_buffer(&site.path, source.clone());
                    let symbols = &mut cache.symbols;
                    let mut graph = match symbols.locate(&site) {
                        _ if options.mode == Mode::Flow && all_functions => {
                            symbols.all_functions(&site, &semantic, &options, &expanded)
                        }
                        _ if options.mode == Mode::File => {
                            symbols.file_graph(&site, &semantic, options.show_anonymous)
                        }
                        _ if options.mode == Mode::Dependencies => {
                            symbols.dependencies(&site.path, &options)
                        }
                        Some(root) if options.mode == Mode::Data => snapshot
                            .as_ref()
                            .and_then(|snapshot| {
                                snapshot
                                    .syntax_layers()
                                    .find(|layer| layer.node().kind() == "translation_unit")
                                    .map(|layer| symbols.data(&root, layer.node(), &semantic))
                            })
                            .unwrap_or_default(),
                        Some(root) => symbols.graph(root, &semantic, &options, &expanded),
                        None => Graph::default(),
                    };
                    graph.annotate(|path| symbols.files.get(path).map(Arc::as_ref));
                    graph
                })
                .await;
            this.update(cx, |this, cx| {
                this.install(graph, cx);
            })
            .log_err();
        }));
    }

    pub(super) fn resolve_calls(&mut self, cx: &mut Context<Self>) {
        if matches!(self.preferences.mode, Mode::Workspace | Mode::Dependencies)
            || self.project.read(cx).is_via_collab()
        {
            return;
        }
        let Some(buffer) = self.buffer.clone() else {
            return;
        };
        let Some(function) = self
            .source
            .as_ref()
            .and_then(|source| source.at(self.cursor_offset()))
        else {
            return;
        };
        let position = function.name_range.start;
        let definition = Site {
            path: self.path.clone(),
            span: function.name_range.clone(),
        };
        let base = function.span.start;
        let calls = function.calls.clone();
        let index = self.index.clone();
        let path = self.path.clone();
        let project = self.project.clone();
        self.resolving = Some(cx.spawn(async move |this, cx| {
            cx.background_executor()
                .timer(Duration::from_millis(160))
                .await;
            let calls = cx
                .background_spawn(async move {
                    let cache = index.lock();
                    calls
                        .iter()
                        .filter(|call| {
                            call.argument_of.is_none() || cache.symbols.has_definition(&call.name)
                        })
                        .cloned()
                        .collect::<Vec<_>>()
                })
                .await;
            let mut semantic = Semantic::default();
            for (id, call) in calls.iter().enumerate() {
                let span = base + call.span.start..base + call.span.end;
                if span.end > buffer.read_with(cx, |buffer, _| buffer.len()) {
                    return;
                }
                let result = project
                    .update(cx, |project, cx| {
                        project.definitions(&buffer, span.start, cx)
                    })
                    .await;
                if let Ok(Some(definitions)) = result
                    && definitions.len() == 1
                    && let Some(target) = cx.update(|cx| location(&definitions[0].target, cx))
                {
                    semantic.targets.insert(
                        Site {
                            path: path.clone(),
                            span,
                        },
                        target,
                    );
                }
                if id % 12 == 11 {
                    this.update(cx, |this, cx| {
                        this.semantic = Arc::new(semantic.clone());
                        this.render_project(cx);
                    })
                    .log_err();
                }
            }
            let items = project
                .update(cx, |project, cx| {
                    project.prepare_call_hierarchy(&buffer, position, cx)
                })
                .await;
            if let Ok(Some(items)) = items
                && let Some(item) = items.into_iter().next()
            {
                let result = project
                    .update(cx, |project, cx| project.incoming_calls(item, cx))
                    .await;
                if let Ok(Some(incoming)) = result {
                    cx.update(|cx| {
                        for call in incoming {
                            let caller = language::Location {
                                buffer: call.from.buffer,
                                range: call.from.selection_range,
                            };
                            if let Some(caller) = location(&caller, cx) {
                                for range in call.from_ranges {
                                    if let Some(site) = location(&range, cx) {
                                        semantic.targets.insert(site.clone(), definition.clone());
                                        semantic.incoming.push((caller.clone(), site));
                                    }
                                }
                            }
                        }
                    });
                }
            }
            this.update(cx, |this, cx| {
                this.semantic = Arc::new(semantic);
                this.render_project(cx);
            })
            .log_err();
        }));
    }
}
