use super::{ease, progress, reduced};
use crate::analysis::Graph;
use collections::HashMap;
use gpui::{App, Instant, Pixels, Point, point, px};
use std::time::Duration;

const REFLOW: Duration = Duration::from_millis(255);
const PAN: Duration = Duration::from_millis(215);
const REVEAL: f32 = 14.;

// Keep incoming siblings apart even when they share a single expansion point.
fn toward(origin: Point<Pixels>, pivot: Option<Point<Pixels>>, fallback: f32) -> Point<Pixels> {
    let Some(pivot) = pivot.filter(|point| *point != origin) else {
        return origin + point(px(0.), px(fallback));
    };
    let delta = pivot - origin;
    let distance = f32::from(delta.x.abs().max(delta.y.abs()));
    origin + delta * (42. / distance).min(0.13)
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) struct Camera {
    pub offset: Point<Pixels>,
    pub zoom: f32,
    pub automatic: bool,
}

struct Move {
    start: Instant,
    from: Camera,
    to: Camera,
}

struct Node {
    origin: Point<Pixels>,
    opacity: f32,
}

pub(crate) struct Leaving {
    pub title: String,
    pub origin: Point<Pixels>,
    pub destination: Point<Pixels>,
    pub opacity: f32,
}

#[derive(Default)]
pub(crate) struct GraphMotion {
    camera: Option<Move>,
    started: Option<Instant>,
    origins: HashMap<String, Node>,
    pub leaving: Vec<Leaving>,
    pub fraction: f32,
    pub anchor: Option<String>,
}

impl GraphMotion {
    pub fn destination(&self) -> Option<Camera> {
        self.camera.as_ref().map(|movement| movement.to)
    }

    pub fn interrupt_camera(&mut self) {
        self.camera = None;
    }

    pub fn interrupt_node(&mut self, key: &str) {
        self.origins.remove(key);
    }

    pub fn pan(&mut self, from: Camera, to: Camera, cx: &App) -> Camera {
        if from == to || reduced(cx) {
            self.camera = None;
            return to;
        }
        if self.destination() != Some(to) {
            self.camera = Some(Move {
                start: cx.background_executor().now(),
                from,
                to,
            });
        }
        from
    }

    pub fn position(&self, key: &str, target: Point<Pixels>) -> Point<Pixels> {
        if let Some(node) = self.origins.get(key) {
            node.origin + (target - node.origin) * self.fraction
        } else {
            target
        }
    }

    pub fn opacity(&self, key: &str) -> f32 {
        if let Some(node) = self.origins.get(key) {
            node.opacity + (1. - node.opacity) * ((self.fraction - 0.24) / 0.76).clamp(0., 1.)
        } else {
            1.
        }
    }

    pub fn edge_opacity(&self, from: &str, to: &str) -> f32 {
        if !self.origins.contains_key(from) && !self.origins.contains_key(to) {
            return 1.;
        }
        ((self.fraction - 0.55) / 0.45).clamp(0., 1.)
    }

    pub fn departing_opacity(&self) -> f32 {
        (1. - self.fraction * 1.9).max(0.)
    }

    pub fn reflow(
        &mut self,
        previous: &Graph,
        old: &HashMap<String, Point<Pixels>>,
        layout: &HashMap<String, Point<Pixels>>,
        placed: &HashMap<String, Point<Pixels>>,
        cx: &App,
    ) {
        let key = self.anchor.take();
        if reduced(cx) || previous.vertices.is_empty() {
            self.finish();
            return;
        }
        // A second index result can change edge certainty without moving a single node.
        if old == layout {
            return;
        }
        let previous_position = |key: &str| {
            placed
                .get(key)
                .or_else(|| old.get(key))
                .map(|&end| self.position(key, end))
        };
        let pivot = key.as_deref().and_then(previous_position);
        let destination = key
            .as_deref()
            .and_then(|key| placed.get(key).or_else(|| layout.get(key)))
            .copied();
        let mut origins = HashMap::default();
        for (key, &end) in layout {
            if placed.contains_key(key) {
                continue;
            }
            let (origin, opacity) = match previous_position(key) {
                Some(start) => (start, self.opacity(key)),
                None => (toward(end, pivot, REVEAL), 0.),
            };
            if origin != end || opacity < 1. {
                origins.insert(key.clone(), Node { origin, opacity });
            }
        }
        let leaving = previous
            .vertices
            .iter()
            .filter(|node| !layout.contains_key(&node.key))
            .filter_map(|node| {
                let origin = previous_position(&node.key)?;
                Some(Leaving {
                    title: node.display_name().to_owned(),
                    origin,
                    destination: toward(origin, destination.or(pivot), -REVEAL),
                    opacity: self.opacity(&node.key),
                })
            })
            .take(96)
            .collect();
        self.leaving = leaving;
        self.origins = origins;
        self.fraction = 0.;
        self.started = Some(cx.background_executor().now());
    }

    fn finish(&mut self) {
        self.started = None;
        self.origins.clear();
        self.leaving.clear();
        self.fraction = 1.;
    }

    pub fn advance(&mut self, camera: &mut Camera, cx: &App) -> bool {
        if self.camera.is_none() && self.started.is_none() {
            return false;
        }
        let now = cx.background_executor().now();
        let instant = reduced(cx);
        if let Some(movement) = &self.camera {
            let fraction = ease(progress(movement.start, now, PAN));
            if instant || fraction >= 1. {
                *camera = movement.to;
                self.camera = None;
            } else {
                let Move { from, to, .. } = movement;
                camera.offset = from.offset + (to.offset - from.offset) * fraction;
                camera.zoom = from.zoom + (to.zoom - from.zoom) * fraction;
            }
        }
        if let Some(start) = self.started {
            self.fraction = ease(progress(start, now, REFLOW));
            if instant || self.fraction >= 1. {
                self.finish();
            }
        }
        self.started.is_some() || self.camera.is_some()
    }
}

#[derive(Default)]
pub(crate) struct IndexProgress {
    started: Option<Instant>,
    completed: Option<Instant>,
    total: usize,
}

impl IndexProgress {
    pub fn update(&mut self, remaining: usize, cx: &App) {
        let now = cx.background_executor().now();
        if remaining > 0 {
            if self.completed.take().is_some() || self.started.is_none() {
                self.started = Some(now);
                self.total = remaining;
            }
            self.total = self.total.max(remaining);
        } else if self.started.is_some() && self.completed.is_none() {
            self.completed = Some(now);
        }
    }

    pub fn bar(&self, remaining: usize, color: gpui::Hsla) -> impl gpui::IntoElement {
        use gpui::{Bounds, Styled, canvas, fill, size};
        let started = self.started;
        let completed = self.completed;
        let amount = 1. - remaining as f32 / self.total.max(1) as f32;
        canvas(
            |_, _, _| (),
            move |bounds, _, window, cx| {
                let Some(start) = started else {
                    return;
                };
                let now = cx.background_executor().now();
                let delay = Duration::from_millis(160);
                if completed.unwrap_or(now).saturating_duration_since(start) < delay {
                    if completed.is_none() && !reduced(cx) {
                        window.request_animation_frame();
                    }
                    return;
                }
                let opacity = if let Some(end) = completed {
                    if reduced(cx) {
                        return;
                    }
                    let alpha = 1. - progress(end, now, Duration::from_millis(210));
                    if alpha <= 0. {
                        return;
                    }
                    window.request_animation_frame();
                    alpha
                } else {
                    1.
                };
                let width = bounds.size.width * amount;
                window.paint_quad(fill(
                    Bounds::new(bounds.origin, size(width, bounds.size.height)),
                    color.opacity(opacity),
                ));
            },
        )
        .absolute()
        .bottom_0()
        .left_0()
        .w_full()
        .h(px(2.))
    }
}
