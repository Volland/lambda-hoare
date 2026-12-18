//! The pinned Charon: its version check, and the extraction run.

use crate::diag::{Error, Result};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The Charon release and commit, and the nightly it builds with (`rust/charon-version`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pin {
    pub version: String,
    pub commit: String,
    pub toolchain: String,
}

impl Pin {
    /// Reads `rust/charon-version`: `charon <version> <commit>`, then the nightly toolchain.
    pub fn read(home: &Path) -> Result<Pin> {
        let path = home.join("rust").join("charon-version");
        let text = std::fs::read_to_string(&path).map_err(|e| Error::io(&path, e))?;
        let mut lines = text.lines();
        let first: Vec<&str> = lines.next().unwrap_or("").split_whitespace().collect();
        let toolchain = lines.next().unwrap_or("").trim().to_string();
        match first.as_slice() {
            ["charon", v, c] => Ok(Pin {
                version: v.to_string(),
                commit: c.to_string(),
                toolchain,
            }),
            _ => Err(Error::Usage(format!(
                "{}: expected `charon <version> <commit>`",
                path.display()
            ))),
        }
    }

    /// Refuses Charon output of any other version (rs-translator#Pinned Charon extraction).
    pub fn check(&self, llbc: &Value) -> Result<()> {
        let file = llbc
            .get("charon_version")
            .and_then(Value::as_str)
            .unwrap_or("none");
        if file == self.version {
            Ok(())
        } else {
            Err(Error::VersionMismatch {
                file: file.to_string(),
                pinned: self.version.clone(),
            })
        }
    }
}

/// The Charon binary: `LH_CHARON`, else `charon` on the `PATH`.
pub fn binary() -> PathBuf {
    std::env::var_os("LH_CHARON")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("charon"))
}

/// Runs the pinned Charon on the crate in `dir`, writing `target/lh/<crate>.llbc`. Each function in
/// `fns` is a `--start-from crate::<fn>` root; none extracts the whole crate.
// @tg: implements:: [[openspec:rs-translator#Pinned Charon extraction]]
pub fn extract(dir: &Path, krate: &str, fns: &[String], pin: &Pin) -> Result<PathBuf> {
    let charon = binary();
    let out = Command::new(&charon).arg("version").output().map_err(|e| {
        Error::Charon(format!(
            "cannot run {} ({e}); set LH_CHARON",
            charon.display()
        ))
    })?;
    let found = String::from_utf8_lossy(&out.stdout);
    let found = found.split_whitespace().next().unwrap_or("").to_string();
    if found != pin.version {
        return Err(Error::VersionMismatch {
            file: found,
            pinned: pin.version.clone(),
        });
    }
    let dir = &std::path::absolute(dir).map_err(|e| Error::io(dir, e))?;
    let dest = dir.join("target").join("lh").join(format!("{krate}.llbc"));
    if let Some(parent) = dest.parent() {
        std::fs::create_dir_all(parent).map_err(|e| Error::io(parent, e))?;
    }
    let mut cmd = Command::new(&charon);
    cmd.current_dir(dir).args([
        "cargo",
        "--monomorphize",
        "--hide-marker-traits",
        "--no-dedup-serialized-ast",
        "--rustc-arg=--cfg=lh_verify",
    ]);
    for f in fns {
        cmd.arg("--start-from").arg(format!("crate::{f}"));
    }
    cmd.arg("--dest-file").arg(&dest);
    let out = cmd.output().map_err(|e| Error::Charon(e.to_string()))?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        let tail: String = err
            .lines()
            .rev()
            .take(20)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect::<Vec<_>>()
            .join("\n");
        return Err(Error::Charon(format!("extraction failed:\n{tail}")));
    }
    Ok(dest)
}

/// Reads Charon output and checks its version.
pub fn load(path: &Path, pin: &Pin) -> Result<Value> {
    let text = std::fs::read_to_string(path).map_err(|e| Error::io(path, e))?;
    let v: Value = serde_json::from_str(&text).map_err(|e| Error::Json {
        path: path.to_path_buf(),
        message: e.to_string(),
    })?;
    pin.check(&v)?;
    Ok(v)
}

/// The crate's source files by Charon file id, for spans.
pub fn files(llbc: &Value) -> Vec<(u64, String)> {
    let files = llbc.pointer("/translated/files").and_then(Value::as_array);
    files
        .into_iter()
        .flatten()
        .filter_map(|f| {
            let id = f.get("id")?.as_u64()?;
            let name = f.get("name")?;
            let name = name
                .get("Local")
                .or_else(|| name.get("Virtual"))
                .and_then(Value::as_str)?;
            Some((id, name.to_string()))
        })
        .collect()
}

/// `file_id:line:col` as `path:line:col`.
pub fn span(files: &[(u64, String)], raw: &str) -> String {
    let mut parts = raw.splitn(2, ':');
    let id = parts.next().and_then(|s| s.parse::<u64>().ok());
    let rest = parts.next();
    match (id, rest) {
        (Some(id), Some(rest)) => match files.iter().find(|(i, _)| *i == id) {
            Some((_, name)) => format!("{name}:{rest}"),
            None => raw.to_string(),
        },
        _ => raw.to_string(),
    }
}

/// The crate's local functions with a body, by path (`crate::f`) — the functions extracted.
pub fn local_functions(llbc: &Value) -> Vec<String> {
    let decls = llbc
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array);
    decls
        .into_iter()
        .flatten()
        .filter_map(|d| {
            let d = d.get("Ok").unwrap_or(d);
            let meta = d.get("item_meta")?;
            if meta.get("is_local")? != &Value::Bool(true)
                || d.pointer("/body/Structured").is_none()
            {
                return None;
            }
            Some(path(meta.get("name")?).join("::"))
        })
        .collect()
}

/// The identifiers of a Charon name, outermost first.
pub fn path(name: &Value) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = name;
    loop {
        let node = cur.get("Untagged").unwrap_or(cur);
        if let Some(id) = node.pointer("/elem/Ident/0").and_then(Value::as_str) {
            out.push(id.to_string());
        }
        match node.get("parent") {
            Some(p) if !p.is_null() => cur = p,
            _ => break,
        }
    }
    out.reverse();
    out
}
