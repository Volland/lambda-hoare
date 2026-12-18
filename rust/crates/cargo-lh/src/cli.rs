//! The command line: `cargo lh extract | translate | check`.

use crate::charon::{self, Pin};
use crate::diag::{Diagnostic, Error, Result};
use crate::spec;
use crate::translate::{self, Translated};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

const USAGE: &str = "\
cargo lh — λHoare's front end for safe Rust (Charon → ELPI → Lean)

USAGE:
    cargo lh extract   [--fn F]... [OPTIONS]   run the pinned Charon: target/lh/<crate>.llbc
    cargo lh translate [--fn F]... [OPTIONS]   write rust/out/<crate>/{Image,Spec}/<f>.lean
    cargo lh check     [--fn F]... [OPTIONS]   translate without writing; report only

OPTIONS:
    --fn F                    a function (its name or crate path); default: every local function
    --llbc FILE               translate this Charon output instead of extracting
    --message-format FMT      human (default) or json: one JSON object per diagnostic
    --lh-home DIR             the λHoare repository (default: LH_HOME, or where cargo-lh was built)
    --no-lean                 do not elaborate the generated files
    --manifest-dir DIR        the crate (default: the current directory)

Exit code: 0 translated, 1 diagnostics about the crate, 2 the command could not run.
Environment: LH_CHARON names the pinned Charon (rust/charon-version); LH_RS_ELPI and LH_OUT_DIR
replace rust/elpi and rust/out (mutation tests).";

/// Parsed options.
#[derive(Debug, Default, Clone)]
pub struct Opts {
    pub cmd: String,
    pub fns: Vec<String>,
    pub llbc: Option<PathBuf>,
    pub json: bool,
    pub home: Option<String>,
    pub no_lean: bool,
    pub dir: Option<PathBuf>,
}

pub fn parse_args(args: &[String]) -> Result<Opts> {
    let mut o = Opts::default();
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = |name: &str| {
            it.next()
                .cloned()
                .ok_or_else(|| Error::Usage(format!("{name} expects a value\n\n{USAGE}")))
        };
        match a.as_str() {
            "--fn" => o.fns.push(val("--fn")?),
            "--llbc" => o.llbc = Some(PathBuf::from(val("--llbc")?)),
            "--message-format" => {
                let v = val("--message-format")?;
                o.json = match v.as_str() {
                    "json" => true,
                    "human" => false,
                    _ => {
                        return Err(Error::Usage(format!(
                            "--message-format is human or json, not {v}"
                        )));
                    }
                }
            }
            "--lh-home" => o.home = Some(val("--lh-home")?),
            "--manifest-dir" => o.dir = Some(PathBuf::from(val("--manifest-dir")?)),
            "--no-lean" => o.no_lean = true,
            "-h" | "--help" => o.cmd = "help".into(),
            c if o.cmd.is_empty() && !c.starts_with('-') => o.cmd = c.to_string(),
            c => return Err(Error::Usage(format!("unexpected argument {c}\n\n{USAGE}"))),
        }
    }
    Ok(o)
}

/// The crate name of the manifest in `dir` (`-` as `_`, as Charon writes it).
fn crate_name(dir: &Path) -> Result<String> {
    let p = dir.join("Cargo.toml");
    let text = std::fs::read_to_string(&p).map_err(|e| Error::io(&p, e))?;
    let mut in_pkg = false;
    for line in text.lines() {
        let l = line.trim();
        if l.starts_with('[') {
            in_pkg = l == "[package]";
        } else if in_pkg
            && l.starts_with("name")
            && let Some(v) = l.split('=').nth(1)
        {
            return Ok(v.trim().trim_matches('"').replace('-', "_"));
        }
    }
    Err(Error::Usage(format!("{}: no [package] name", p.display())))
}

/// Runs the command; returns the exit code.
pub fn run(args: &[String]) -> u8 {
    let o = match parse_args(args) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("{e}");
            return 2;
        }
    };
    match o.cmd.as_str() {
        "help" | "" => {
            println!("{USAGE}");
            if o.cmd.is_empty() { 2 } else { 0 }
        }
        "extract" | "translate" | "check" => match go(&o) {
            Ok(diags) => {
                for d in &diags {
                    if o.json {
                        println!("{}", d.to_json());
                    } else {
                        eprintln!("{}", d.human());
                    }
                }
                u8::from(!diags.is_empty())
            }
            Err(e) => {
                if o.json {
                    let code = if matches!(e, Error::VersionMismatch { .. }) {
                        "version"
                    } else {
                        "error"
                    };
                    println!(
                        "{}",
                        serde_json::json!({"stage": "cargo-lh", "kind": code, "message": e.to_string()})
                    );
                } else {
                    eprintln!("error: {e}");
                }
                2
            }
        },
        c => {
            eprintln!("unknown command {c}\n\n{USAGE}");
            2
        }
    }
}

fn say(o: &Opts, msg: String) {
    if !o.json {
        println!("{msg}");
    }
}

fn go(o: &Opts) -> Result<Vec<Diagnostic>> {
    let home = translate::home(o.home.as_deref());
    let pin = Pin::read(&home)?;
    let dir = o.dir.clone().unwrap_or_else(|| PathBuf::from("."));
    let llbc = match (&o.llbc, o.cmd.as_str()) {
        (Some(p), c) if c != "extract" => p.clone(),
        _ => {
            let krate = crate_name(&dir)?;
            let short: Vec<String> = o
                .fns
                .iter()
                .map(|f| translate::short(f).to_string())
                .collect();
            let p = charon::extract(&dir, &krate, &short, &pin)?;
            let v = charon::load(&p, &pin)?;
            say(
                o,
                format!(
                    "charon {} ({}): wrote {}",
                    pin.version,
                    pin.commit,
                    p.display()
                ),
            );
            say(
                o,
                format!("extracted: {}", charon::local_functions(&v).join(", ")),
            );
            if o.cmd == "extract" {
                return Ok(Vec::new());
            }
            p
        }
    };
    let (v, mut res) = translate::translate(&home, &llbc, &o.fns)?;
    let krate = v
        .pointer("/translated/crate_name")
        .and_then(Value::as_str)
        .unwrap_or("crate")
        .to_string();
    // Contracts of the selected functions.
    let wanted = |func: &str| {
        o.fns.is_empty()
            || o.fns
                .iter()
                .any(|f| f == func || f == translate::short(func))
    };
    let specs: Vec<spec::FnSpec> = spec::collect(&v)
        .into_iter()
        .filter(|s| wanted(&s.func))
        .collect();
    for s in &specs {
        for c in &s.clauses {
            let kind = c.attr().trim_start_matches("lh::");
            say(o, format!("{} {kind}: {}", s.func, c.text()));
        }
    }
    let mut spec_out: Vec<(spec::FnSpec, String, String)> = Vec::new();
    let mut facts = String::new();
    let mut names: Vec<String> = Vec::new();
    // Each checked clause also alone, as `<f>#<index>`, for spec conformance (`Check.lean`).
    let mut singles: Vec<(spec::FnSpec, usize)> = Vec::new();
    for s in &specs {
        match spec::input(s) {
            Ok(f) => {
                facts.push_str(&f);
                names.push(s.func.clone());
                for c in spec::checked(s) {
                    let mut one = s.clone();
                    one.func = format!("{}#{}", s.func, c.index);
                    one.clauses = vec![s.clauses[c.index].clone()];
                    if let Ok(f) = spec::input(&one) {
                        facts.push_str(&f);
                        names.push(one.func.clone());
                        singles.push((s.clone(), c.index));
                    }
                }
            }
            Err(ds) => res.diagnostics.extend(ds),
        }
    }
    let mut checks: Vec<(String, usize, String, String)> = Vec::new();
    if !facts.is_empty() {
        let input = translate::work_file(&llbc, "lhspec.elpi");
        std::fs::write(&input, &facts).map_err(|e| Error::io(&input, e))?;
        let exe = home.join("rust/.lake/build/bin/lh-rs");
        let out = Command::new(&exe)
            .arg("spec")
            .arg(translate::elpi_dir(&home))
            .arg(&input)
            .args(&names)
            .output()
            .map_err(|e| Error::Translator(e.to_string()))?;
        let _ = std::fs::remove_file(&input);
        if out.status.code() == Some(2) {
            return Err(Error::Translator(
                String::from_utf8_lossy(&out.stderr).into_owned(),
            ));
        }
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let r: Value = serde_json::from_str(line)
                .map_err(|e| Error::Translator(format!("{e}: {line}")))?;
            let name = r["fn"].as_str().unwrap_or("");
            if let Some((f, i)) = name.split_once('#') {
                if r["ok"] == Value::Bool(true) {
                    let pre = r["pre"].as_str().unwrap_or("").to_string();
                    let post = r["post"].as_str().unwrap_or("").to_string();
                    checks.push((f.to_string(), i.parse().unwrap_or(0), pre, post));
                }
                continue;
            }
            let Some(s) = specs.iter().find(|s| s.func == name) else {
                continue;
            };
            if r["ok"] == Value::Bool(true) {
                let pre = r["pre"].as_str().unwrap_or("").to_string();
                let post = r["post"].as_str().unwrap_or("").to_string();
                spec_out.push((s.clone(), pre, post));
            } else {
                res.diagnostics.push(Diagnostic {
                    stage: "spec".into(),
                    func: s.func.clone(),
                    span: s.span.clone(),
                    charon_ctor: None,
                    rule: Some("rust/elpi/lh_rs_spec.elpi".into()),
                    message: r["message"].as_str().unwrap_or("?").to_string(),
                    doc: "rust/docs/contracts.md#errors".into(),
                });
            }
        }
    }
    if o.cmd == "check" {
        say(
            o,
            format!(
                "checked {} functions, {} contracts",
                res.images.len(),
                spec_out.len()
            ),
        );
        return Ok(res.diagnostics);
    }
    let images: Vec<Translated> = res.images.clone();
    let mut files = translate::write_outputs(&home, &v, &images)?;
    let spec_dir = translate::out_root(&home).join(&krate).join("Spec");
    std::fs::create_dir_all(&spec_dir).map_err(|e| Error::io(&spec_dir, e))?;
    let mut spec_files = Vec::new();
    for (s, pre, post) in &spec_out {
        let p = spec_dir.join(format!("{}.lean", translate::short(&s.func)));
        std::fs::write(&p, spec::spec_file(&krate, s, pre, post)).map_err(|e| Error::io(&p, e))?;
        spec_files.push((s.clone(), p));
    }
    write_review(&home, &krate, &spec_out)?;
    let ok_specs: Vec<spec::FnSpec> = spec_out.iter().map(|(s, _, _)| s.clone()).collect();
    let out_dir = translate::out_root(&home).join(&krate);
    let p = out_dir.join("spec_eval.rs");
    std::fs::write(&p, spec::eval_file(&ok_specs)).map_err(|e| Error::io(&p, e))?;
    let p = out_dir.join("Check.lean");
    std::fs::write(&p, spec::check_file(&krate, &checks)).map_err(|e| Error::io(&p, e))?;
    files.push(p);
    let p = out_dir.join("specs.json");
    std::fs::write(&p, spec::specs_json(&ok_specs) + "\n").map_err(|e| Error::io(&p, e))?;
    for t in &images {
        say(o, format!("translated {} (id {})", t.func, t.id));
    }
    if !o.no_lean {
        for f in files.drain(..) {
            if let Some(d) = translate::elaborate(&home, &f) {
                res.diagnostics.push(d);
            }
        }
        for (s, f) in &spec_files {
            if let Some(mut d) = translate::elaborate(&home, f) {
                d.stage = "spec".into();
                d.func = s.func.clone();
                d.span = format!("{} ({}) — Lean: {}", s.span, attrs_of(s), d.span);
                d.message = "the contract does not elaborate".into();
                d.doc = "rust/docs/contracts.md#errors".into();
                res.diagnostics.push(d);
            }
        }
    }
    Ok(res.diagnostics)
}

fn attrs_of(s: &spec::FnSpec) -> String {
    let mut a: Vec<&str> = s.clauses.iter().map(spec::Clause::attr).collect();
    a.dedup();
    a.join(", ")
}

/// `rust/out/<crate>/specs.md`: every contract beside the Lean it became; quantified and `_lean`
/// clauses are marked for review (rs-contracts#Generated contracts are checked against the source spec).
fn write_review(home: &Path, krate: &str, specs: &[(spec::FnSpec, String, String)]) -> Result<()> {
    let mut md = format!(
        "# Contracts of `{krate}` and their Lean\n\nGENERATED by `cargo lh translate`. Clauses marked **review** \
         are not checked by spec conformance (quantified, or raw Lean): read them against the Lean.\n"
    );
    for (s, pre, post) in specs {
        md.push_str(&format!("\n## `{}`\n\n", s.func));
        for c in &s.clauses {
            let i = s.clauses.iter().position(|d| d == c).unwrap_or(0);
            let mark = if spec::checkable(s, i) {
                "checked"
            } else {
                "**review**"
            };
            md.push_str(&format!("- {mark}: `{}({})`\n", c.attr(), c.text()));
        }
        md.push_str(&format!("\n```lean\npre := {pre}\npost := {post}\n```\n"));
    }
    let p = translate::out_root(home).join(krate).join("specs.md");
    std::fs::write(&p, md).map_err(|e| Error::io(&p, e))
}
