mod graph;
mod tabs;

pub(super) use graph::{Camera, GraphMotion, IndexProgress};
pub(super) use tabs::Indicator;

use gpui::{App, Instant};
use std::time::Duration;

pub(super) fn reduced(cx: &App) -> bool {
    if cx.reduce_motion() {
        return true;
    }
    #[cfg(target_os = "macos")]
    return objc2_app_kit::NSWorkspace::sharedWorkspace().accessibilityDisplayShouldReduceMotion();
    #[cfg(not(target_os = "macos"))]
    false
}

fn progress(start: Instant, now: Instant, duration: Duration) -> f32 {
    let elapsed = now.saturating_duration_since(start).as_secs_f32();
    (elapsed / duration.as_secs_f32()).min(1.)
}

fn ease(fraction: f32) -> f32 {
    1. - (1. - fraction).powi(3)
}
