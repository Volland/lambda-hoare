//! Translation: Charon's JSON as `j.*` terms, the ELPI translator (`lake exe lh-rs translate`), and
//! the generated Lean files under `rust/out/<crate>/`.

use crate::charon::{self, Pin};
use crate::diag::{Diagnostic, Error, Result};
use crate::jterm;
use crate::opaque::{self, OpaqueCall};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Where λHoare lives: `--lh-home`, `LH_HOME`, or the repository this binary was built in.
pub fn home(flag: Option<&str>) -> PathBuf {
    if let Some(h) = flag {
        return PathBuf::from(h);
    }
    if let Some(h) = std::env::var_os("LH_HOME") {
        return PathBuf::from(h);
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// One translated function: its image in the signature's syntax and as a Lean term.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Translated {
    pub func: String,
    pub id: u64,
    pub args: u64,
    pub table: String,
    pub lean: String,
    /// The opaque calls the function reaches, for the `std` contracts.
    pub opaque: Vec<OpaqueCall>,
}

/// The result of translating a crate: images and diagnostics.
#[derive(Debug, Default)]
pub struct Outcome {
    pub images: Vec<Translated>,
    pub diagnostics: Vec<Diagnostic>,
}

/// The documentation anchor for a refusal.
fn doc_for(message: &str) -> &'static str {
    if message.starts_with("generic item not monomorphised") {
        "rust/docs/translator.md#generic"
    } else {
        "rust/docs/translator.md#unsupported"
    }
}

/// The `lh-rs` executable, built on demand (`lake build lh-rs` in `rust/`).
fn translator(home: &Path) -> Result<PathBuf> {
    let rust = home.join("rust");
    let exe = rust.join(".lake").join("build").join("bin").join("lh-rs");
    if !exe.exists() {
        let st = Command::new("lake")
            .args(["build", "lh-rs"])
            .current_dir(&rust)
            .output()
            .map_err(|e| Error::Translator(format!("cannot run lake ({e})")))?;
        if !st.status.success() {
            return Err(Error::Translator(
                String::from_utf8_lossy(&st.stdout).into_owned(),
            ));
        }
    }
    Ok(exe)
}

/// Translates the functions `fns` (every local function when empty) of the Charon output at
/// `llbc`, writing the `j.*` terms next to it.
// @tg: implements:: [[openspec:rs-translator#Unsupported constructs fail closed]]
pub fn translate(home: &Path, llbc: &Path, fns: &[String]) -> Result<(Value, Outcome)> {
    let pin = Pin::read(home)?;
    let v = charon::load(llbc, &pin)?;
    let input = work_file(llbc, "lhin.elpi");
    let crate_term = jterm::term(v.get("translated").unwrap_or(&Value::Null));
    std::fs::write(&input, format!("lh.rs.in.crate {crate_term}.\n"))
        .map_err(|e| Error::io(&input, e))?;
    let exe = translator(home)?;
    let out = Command::new(&exe)
        .arg("translate")
        .arg(elpi_dir(home))
        .arg(&input)
        .args(fns)
        .output()
        .map_err(|e| Error::Translator(e.to_string()))?;
    let _ = std::fs::remove_file(&input);
    if out.status.code() == Some(2) || out.status.code().is_none() {
        return Err(Error::Translator(
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ));
    }
    let files = charon::files(&v);
    let krate = v
        .pointer("/translated/crate_name")
        .and_then(Value::as_str)
        .unwrap_or("crate");
    let mut res = Outcome::default();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let r: Value =
            serde_json::from_str(line).map_err(|e| Error::Translator(format!("{e}: {line}")))?;
        let f = r["fn"].as_str().unwrap_or("?").to_string();
        let func = if f.contains("::") {
            f.clone()
        } else {
            format!("{krate}::{f}")
        };
        if r["ok"] == Value::Bool(true) {
            let table = r["table"].as_str().unwrap_or("").to_string();
            res.images.push(Translated {
                func,
                id: r["id"].as_u64().unwrap_or(0),
                args: r["args"].as_u64().unwrap_or(0),
                opaque: opaque::opaque_calls(&v, &table),
                table,
                lean: r["lean"].as_str().unwrap_or("").to_string(),
            });
        } else {
            for b in r["bad"].as_array().into_iter().flatten() {
                let ctor = b["ctor"].as_str().unwrap_or("?").to_string();
                let span = charon::span(&files, b["span"].as_str().unwrap_or("?"));
                let is_ctor = ctor.contains("::") && !ctor.contains(' ');
                res.diagnostics.push(Diagnostic {
                    stage: "translate".into(),
                    func: func.clone(),
                    span,
                    charon_ctor: is_ctor.then(|| ctor.clone()),
                    rule: (!is_ctor).then(|| "rust/elpi/lh_rs_translate.elpi".to_string()),
                    message: if is_ctor {
                        "unsupported in R1".into()
                    } else {
                        ctor.clone()
                    },
                    doc: doc_for(&ctor).into(),
                });
            }
        }
    }
    Ok((v, res))
}

/// The short name of a function path (`crate::f` → `f`).
pub fn short(func: &str) -> &str {
    func.rsplit("::").next().unwrap_or(func)
}

/// A unary numeral of the export, in dot notation.
fn num_lean(n: u64) -> String {
    (0..n).fold(".z".to_string(), |acc, _| format!("(.s {acc})"))
}

/// The Lean string literal of a text.
fn lean_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The generated Lean file of one function: its table, id and image.
// @tg: implements:: [[openspec:rs-translator#Lean image output]]
pub fn image_file(krate: &str, charon_version: &str, t: &Translated) -> String {
    let f = short(&t.func);
    format!(
        "-- GENERATED by `cargo lh translate` from Charon {charon_version} output; do not edit.\n\
         -- UNTRUSTED: a translation of `{func}`; conformance checks it against rustc and Miri.\n\
         import LambdaHoareRust\n\n\
         namespace LambdaHoare.Rust.Out.{krate}\n\n\
         /-- The function table `{func}` reaches (Charon declaration ids). -/\n\
         def {f}.table : LambdaHoare.Rust.Llbc.Fntable :=\n  {lean}\n\n\
         /-- The id of `{func}` in its table. -/\n\
         def {f}.id : LambdaHoare.Rust.Llbc.Num := {id}\n\n\
         /-- `{func}` for `#lh_rs_run`. -/\n\
         def {f}.image : LambdaHoare.Rust.Image where\n  table := {table}\n  fns := [({fname}, {n})]\n\n\
         {opaques}\
         end LambdaHoare.Rust.Out.{krate}\n",
        func = t.func,
        lean = t.lean,
        id = num_lean(t.id),
        table = lean_str(&t.table),
        fname = lean_str(f),
        n = t.id,
        opaques = opaques_def(t),
    )
}

/// `f.opaques`: the opaque calls `f` reaches; nothing when there are none.
fn opaques_def(t: &Translated) -> String {
    if t.opaque.is_empty() {
        return String::new();
    }
    let rows: Vec<String> = t
        .opaque
        .iter()
        .map(|c| {
            let types: Vec<String> = c.types.iter().map(|t| lean_str(t)).collect();
            // an empty list is the field's default (`[]` is a token of the signature's syntax)
            let types = if types.is_empty() {
                String::new()
            } else {
                format!(", types := [{}]", types.join(", "))
            };
            format!(
                "  {{ id := {}, path := {}{types},\n    caller := {}, span := {} }}",
                c.id,
                lean_str(&c.path),
                lean_str(&c.caller),
                lean_str(&c.span),
            )
        })
        .collect();
    format!(
        "/-- The calls `{func}` reaches whose callee has no body here: each needs an assumed contract. -/\n\
         def {f}.opaques : List LambdaHoare.Rust.OpaqueCall := [\n{rows}\n]\n\n",
        func = t.func,
        f = short(&t.func),
        rows = rows.join(",\n"),
    )
}

/// `Names.lean`: the Rust paths of the translated functions and their ids.
pub fn names_file(krate: &str, images: &[Translated]) -> String {
    let rows: Vec<String> = images
        .iter()
        .map(|t| format!("  ({}, {})", lean_str(&t.func), t.id))
        .collect();
    format!(
        "-- GENERATED by `cargo lh translate`; do not edit.\n\n\
         namespace LambdaHoare.Rust.Out.{krate}\n\n\
         /-- Rust paths of the translated functions and their Charon ids. -/\n\
         def names : List (String × Nat) := [\n{}\n]\n\n\
         end LambdaHoare.Rust.Out.{krate}\n",
        rows.join(",\n")
    )
}

/// A scratch file for the ELPI input made from `llbc`, private to this process (runs in parallel
/// on the same Charon output do not share it).
pub fn work_file(llbc: &Path, ext: &str) -> PathBuf {
    let stem = llbc.file_stem().and_then(|s| s.to_str()).unwrap_or("crate");
    std::env::temp_dir().join(format!("cargo-lh-{}-{stem}.{ext}", std::process::id()))
}

/// A path relative to the repository when it is inside it.
fn shown(home: &Path, p: &Path) -> String {
    let home = home.canonicalize().unwrap_or_else(|_| home.to_path_buf());
    let p = p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    p.strip_prefix(&home).unwrap_or(&p).display().to_string()
}

/// The ELPI clauses: `LH_RS_ELPI` (mutation tests), else `rust/elpi`.
pub fn elpi_dir(home: &Path) -> PathBuf {
    std::env::var_os("LH_RS_ELPI")
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join("rust").join("elpi"))
}

/// Where generated files go: `LH_OUT_DIR` (mutation tests), else `rust/out`.
pub fn out_root(home: &Path) -> PathBuf {
    std::env::var_os("LH_OUT_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join("rust").join("out"))
}

/// Writes `rust/out/<crate>/Image/<f>.lean`, `Names.lean` and `images.json` (for conformance).
/// Returns the image files written.
pub fn write_outputs(home: &Path, llbc: &Value, images: &[Translated]) -> Result<Vec<PathBuf>> {
    let krate = llbc
        .pointer("/translated/crate_name")
        .and_then(Value::as_str)
        .unwrap_or("crate");
    let version = llbc
        .get("charon_version")
        .and_then(Value::as_str)
        .unwrap_or("?");
    let dir = out_root(home).join(krate);
    let img = dir.join("Image");
    std::fs::create_dir_all(&img).map_err(|e| Error::io(&img, e))?;
    let mut written = Vec::new();
    for t in images {
        let p = img.join(format!("{}.lean", short(&t.func)));
        std::fs::write(&p, image_file(krate, version, t)).map_err(|e| Error::io(&p, e))?;
        written.push(p);
    }
    let names = dir.join("Names.lean");
    std::fs::write(&names, names_file(krate, images)).map_err(|e| Error::io(&names, e))?;
    let mut fns = serde_json::Map::new();
    for t in images {
        fns.insert(
            short(&t.func).to_string(),
            json!({"path": t.func, "id": t.id, "args": t.args, "table": t.table,
                   "file": shown(home, &img.join(format!("{}.lean", short(&t.func))))}),
        );
    }
    let ij = dir.join("images.json");
    let doc = json!({"crate": krate, "charon": version, "functions": Value::Object(fns)});
    let text = serde_json::to_string_pretty(&doc).unwrap_or_default() + "\n";
    std::fs::write(&ij, text).map_err(|e| Error::io(&ij, e))?;
    Ok(written)
}

/// Elaborates a generated file with `lake env lean` in `rust/`; a failure is a translator bug.
pub fn elaborate(home: &Path, file: &Path) -> Option<Diagnostic> {
    let out = Command::new("lake")
        .args(["env", "lean"])
        .arg(file)
        .current_dir(home.join("rust"))
        .output();
    match out {
        Ok(o) if o.status.success() => None,
        Ok(o) => Some(Diagnostic {
            stage: "lean".into(),
            func: file.display().to_string(),
            span: String::from_utf8_lossy(&o.stdout)
                .lines()
                .next()
                .unwrap_or("?")
                .to_string(),
            charon_ctor: None,
            rule: Some("lake env lean".into()),
            message: "the generated image does not elaborate: a translator bug".into(),
            doc: "rust/docs/translator.md#unsupported".into(),
        }),
        Err(e) => Some(Diagnostic {
            stage: "lean".into(),
            func: file.display().to_string(),
            span: "?".into(),
            charon_ctor: None,
            rule: Some("lake env lean".into()),
            message: format!("cannot run lake: {e}"),
            doc: "rust/docs/translator.md#unsupported".into(),
        }),
    }
}
