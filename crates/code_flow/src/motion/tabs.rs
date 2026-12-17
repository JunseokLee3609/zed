use super::{ease, progress, reduced};
use gpui::{App, Bounds, Div, Instant, Pixels, canvas, div, fill, point, px, size};
use std::{cell::Cell, rc::Rc, time::Duration};
use ui::prelude::*;

const TRAVEL: Duration = Duration::from_millis(235);

#[derive(Clone, Copy)]
struct Slide {
    from: Bounds<Pixels>,
    to: Bounds<Pixels>,
    index: usize,
    start: Instant,
}

impl Slide {
    fn sample(self, now: Instant) -> (Bounds<Pixels>, bool) {
        let elapsed = progress(self.start, now, TRAVEL);
        if elapsed >= 1. || self.from == self.to {
            return (self.to, false);
        }
        let leading = ease((elapsed * 1.38).min(1.));
        let trailing = ease(elapsed);
        let (left, right) = if self.from.origin.y != self.to.origin.y {
            (trailing, trailing)
        } else if self.from.origin.x < self.to.origin.x {
            (trailing, leading)
        } else {
            (leading, trailing)
        };
        let start = self.from.origin;
        let delta = self.to.origin - start;
        let origin = start + point(delta.x * left, delta.y * trailing);
        let end = self.from.right() + (self.to.right() - self.from.right()) * right;
        (
            Bounds::new(origin, size(end - origin.x, self.to.size.height)),
            true,
        )
    }
}

#[derive(Default)]
pub(crate) struct Indicator {
    slide: Rc<Cell<Option<Slide>>>,
}

impl Indicator {
    pub(crate) fn row(&self, selected: usize, cx: &App) -> Div {
        let slide = self.slide.clone();
        let color = cx.theme().colors().text_accent.opacity(0.16);
        let background = canvas(
            |_, _, _| (),
            move |bounds, _, window, cx| {
                if let Some(state) = slide.get() {
                    let (mut pill, active) = state.sample(cx.background_executor().now());
                    pill.origin += bounds.origin;
                    window.paint_quad(fill(pill, color).corner_radii(px(7.)));
                    if active {
                        window.request_animation_frame();
                    }
                }
            },
        )
        .absolute()
        .size_full();
        let slide = self.slide.clone();
        div()
            .flex()
            .flex_row()
            .items_center()
            .relative()
            .child(background)
            .on_children_prepainted(move |children, _, cx| {
                // The canvas is the first child. Store coordinates relative to it so
                // moving the dock never sends a highlight across the editor.
                let Some((canvas, items)) = children.split_first() else {
                    return;
                };
                let Some(mut to) = items.get(selected).copied() else {
                    return;
                };
                to.origin -= canvas.origin;
                let now = cx.background_executor().now();
                let from = if let Some(old) = slide.get()
                    && !reduced(cx)
                {
                    if old.index == selected {
                        if old.to == to {
                            return;
                        }
                        to
                    } else {
                        old.sample(now).0
                    }
                } else {
                    to
                };
                slide.set(Some(Slide {
                    from,
                    to,
                    index: selected,
                    start: now,
                }));
            })
    }
}
