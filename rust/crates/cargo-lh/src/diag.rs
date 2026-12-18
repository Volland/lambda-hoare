//! Errors and diagnostics. A diagnostic is one finding about the user's crate (a refused construct,
//! a spec error); an [`Error`] stops the command (a missing tool, a version mismatch).

use serde_json::{Value, json};
use std::path::PathBuf;

/// One finding, printed as text or as one JSON object (`--message-format json`).
// @tg: implements:: [[openspec:rs-translator#cargo lh command line]]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// `extract`, `translate`, `spec` or `lean`.
    pub stage: String,
    /// The function's path, such as `s5_conformance::incr`.
    pub func: String,
    /// `file:line:col`, or `?`.
    pub span: String,
    /// The Charon constructor refused, if any.
    pub charon_ctor: Option<String>,
    /// The rule (ELPI file or predicate) that reported it, if no constructor applies.
    pub rule: Option<String>,
    pub message: String,
    /// The documentation anchor that explains the finding.
    pub doc: String,
}

impl Diagnostic {
    pub fn to_json(&self) -> Value {
        let mut v = json!({
            "stage": self.stage,
            "fn": self.func,
            "span": self.span,
            "message": self.message,
            "doc": self.doc,
        });
        if let Some(c) = &self.charon_ctor {
            v["charon_ctor"] = json!(c);
        }
        if let Some(r) = &self.rule {
            v["rule"] = json!(r);
        }
        v
    }

    pub fn human(&self) -> String {
        let what = self
            .charon_ctor
            .as_deref()
            .or(self.rule.as_deref())
            .unwrap_or("");
        let what = if what.is_empty() {
            String::new()
        } else {
            format!(" [{what}]")
        };
        format!(
            "error[{}]: {}: {}{} at {} (see {})",
            self.stage, self.func, self.message, what, self.span, self.doc
        )
    }
}

/// An error that stops `cargo lh`. Exit code 2 (1 is for diagnostics about the crate).
#[derive(Debug, thiserror::Error)]
pub enum Error {
    #[error("{0}")]
    Usage(String),
    #[error("reading {path}: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("{path} is not Charon output: {message}")]
    Json { path: PathBuf, message: String },
    #[error("charon version mismatch: file {file}, pinned {pinned}")]
    VersionMismatch { file: String, pinned: String },
    #[error("charon: {0}")]
    Charon(String),
    #[error("translator (lake exe lh-rs): {0}")]
    Translator(String),
}

impl Error {
    pub fn io(path: impl Into<PathBuf>, source: std::io::Error) -> Self {
        Error::Io {
            path: path.into(),
            source,
        }
    }
}

pub type Result<T> = std::result::Result<T, Error>;
