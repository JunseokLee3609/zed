use super::*;
use analysis::{Kind, Site, Vertex};
use std::path::Path;

#[derive(Default)]
pub(super) struct WorkspaceMap {
    pub roots: Vec<PathBuf>,
    pub children: HashMap<PathBuf, Vec<PathBuf>>,
    pub unloaded: HashMap<PathBuf, project::ProjectEntryId>,
    pub expansion: Expansion,
}

#[derive(Clone, Default)]
pub(super) struct Expansion {
    opened: HashSet<PathBuf>,
    closed: HashSet<PathBuf>,
    collapsed: bool,
}

impl WorkspaceMap {
    pub fn is_open(&self, path: &Path) -> bool {
        self.children.contains_key(path)
            && (self.expansion.opened.contains(path)
                || (!self.expansion.collapsed
                    && !self.expansion.closed.contains(path)
                    && self.roots.iter().any(|root| root == path)))
    }

    pub fn set_open(&mut self, path: PathBuf, open: bool) {
        if open {
            self.expansion.closed.remove(&path);
            self.expansion.opened.insert(path);
        } else {
            self.expansion.opened.remove(&path);
            self.expansion.closed.insert(path);
        }
    }

    pub fn collapse(&mut self) {
        self.expansion = Expansion {
            collapsed: true,
            ..Default::default()
        };
    }

    pub fn add_folder(&mut self, path: PathBuf) {
        if let Some(parent) = path.parent() {
            self.children
                .entry(parent.to_owned())
                .or_default()
                .push(path);
        }
    }

    pub fn graph(&self) -> Graph {
        let mut graph = Graph::default();
        let mut pending: Vec<_> = self
            .roots
            .iter()
            .rev()
            .map(|root| (root, None, 0))
            .collect();
        while let Some((folder, parent, rank)) = pending.pop() {
            let id = graph.vertices.len();
            let name = folder.file_name().unwrap_or_else(|| folder.as_os_str());
            graph.vertices.push(Vertex {
                key: format!("folder:{}", folder.display()),
                title: name.to_string_lossy().into_owned(),
                detail: String::new(),
                kind: Kind::Folder,
                site: Site {
                    path: folder.clone(),
                    span: 0..0,
                },
                rank,
            });
            if let Some(parent) = parent {
                graph.connect(parent, id, "Contains", None, false);
            } else if graph.root.is_none() {
                graph.root = Some(id);
            }
            if self.is_open(folder)
                && let Some(children) = self.children.get(folder)
            {
                pending.extend(
                    children
                        .iter()
                        .rev()
                        .map(|child| (child, Some(id), rank + 1)),
                );
            }
        }
        graph
    }
}

impl CodeFlow {
    pub(super) fn load_folders(&mut self, cx: &mut Context<Self>) {
        let snapshots: Vec<_> = self
            .project
            .read(cx)
            .visible_worktrees(cx)
            .map(|worktree| worktree.read(cx).snapshot())
            .collect();
        self.indexing = Some(cx.spawn(async move |this, cx| {
            let mut folders = cx
                .background_spawn(async move {
                    let mut folders = WorkspaceMap::default();
                    for snapshot in snapshots {
                        if snapshot.root_entry().is_none_or(|entry| !entry.is_dir()) {
                            continue;
                        }
                        folders.roots.push(snapshot.abs_path().to_path_buf());
                        for entry in snapshot.directories(true, 0) {
                            if entry.path.is_empty()
                                || entry.is_external
                                || entry.is_private
                                || entry.is_hidden
                                || entry.canonical_path.is_some()
                            {
                                continue;
                            }
                            let path = snapshot.absolutize(&entry.path);
                            if entry.kind.is_unloaded() {
                                folders.unloaded.insert(path.clone(), entry.id);
                                folders.children.entry(path.clone()).or_default();
                            }
                            folders.add_folder(path);
                        }
                    }
                    folders
                })
                .await;
            this.update(cx, |this, cx| {
                if this.preferences.mode == Mode::Workspace {
                    folders.expansion = std::mem::take(&mut this.map.expansion);
                    this.map = folders;
                    this.refresh_map(cx);
                }
            })
            .log_err();
        }));
    }

    pub(super) fn refresh_map(&mut self, cx: &mut Context<Self>) {
        self.install(self.map.graph(), cx);
    }
}
