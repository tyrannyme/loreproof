//! Loreproof explainer: justifications of violations, their flags and the JSON output of `lpx check --json`, as
//! specified in `docs/explain-spec.md`, rebuilt from the kernel's model. Untrusted: nothing may be called proved on
//! the strength of an explanation. Also the text helpers that the kernel no longer has (`text`).
#![forbid(unsafe_code)]

mod json;
mod justify;
pub mod text;

pub use json::check_json;
pub use justify::{guard_text, Flags, Guard, Justifier, Node, Tree};

/// The version of `docs/explain-spec.md` that this explainer implements.
pub const VERSION: &str = "1.0";
