//! `cargo lh` end to end, on Charon output committed under `rust/tests/charon/` (so that only the
//! extraction test needs Charon: it runs when `LH_CHARON` names the pinned binary). Every test
//! writes into its own `LH_OUT_DIR`, never into `rust/out/`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repository root")
}

fn tmp(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("cargo-lh-test-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("temp dir");
    d
}

fn lh(args: &[&str], out: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_cargo-lh"))
        .arg("lh")
        .args(args)
        .env("LH_HOME", root())
        .env("LH_OUT_DIR", out)
        .output()
        .expect("cargo-lh runs")
}

fn llbc(name: &str) -> String {
    root()
        .join("rust/tests/charon")
        .join(name)
        .display()
        .to_string()
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn json_lines(o: &Output) -> Vec<serde_json::Value> {
    String::from_utf8_lossy(&o.stdout)
        .lines()
        .filter_map(|l| serde_json::from_str(l).ok())
        .collect()
}

// @tg: verifies:: [[openspec:rs-translator#Pinned Charon extraction#Extract the S5 crate]]
#[test]
fn extract_the_s5_crate() {
    let Ok(charon) = std::env::var("LH_CHARON") else {
        eprintln!("skipped: LH_CHARON does not name the pinned Charon");
        return;
    };
    let dir = root().join("rust/examples/s5");
    let o = Command::new(env!("CARGO_BIN_EXE_cargo-lh"))
        .args([
            "lh",
            "extract",
            "--fn",
            "sum_slice",
            "--fn",
            "get_or_zero",
            "--fn",
            "incr",
        ])
        .current_dir(&dir)
        .env("LH_HOME", root())
        .env("LH_CHARON", charon)
        .output()
        .expect("cargo-lh runs");
    let t = text(&o);
    assert!(o.status.success(), "{t}");
    assert!(t.contains("charon 0.1.343 (a6031c2"), "{t}");
    assert!(
        t.contains("s5_conformance::sum_slice, s5_conformance::get_or_zero, s5_conformance::incr"),
        "{t}"
    );
    assert!(dir.join("target/lh/s5_conformance.llbc").exists());
}

// @tg: verifies:: [[openspec:rs-translator#Pinned Charon extraction#Wrong Charon version is refused]]
#[test]
fn wrong_charon_version_is_refused() {
    let out = tmp("version");
    let src = std::fs::read_to_string(llbc("s5_conformance.llbc")).expect("llbc");
    let bad = out.join("old.llbc");
    std::fs::write(
        &bad,
        src.replacen(
            "\"charon_version\":\"0.1.343\"",
            "\"charon_version\":\"0.1.300\"",
            1,
        ),
    )
    .expect("write");
    let o = lh(&["translate", "--llbc", &bad.display().to_string()], &out);
    assert_eq!(o.status.code(), Some(2), "{}", text(&o));
    assert!(
        text(&o).contains("charon version mismatch: file 0.1.300, pinned 0.1.343"),
        "{}",
        text(&o)
    );
}

// @tg: verifies:: [[openspec:rs-translator#cargo lh command line#JSON diagnostics]]
// @tg: verifies:: [[openspec:rs-translator#Unsupported constructs fail closed#Inline assembly is refused]]
#[test]
fn inline_assembly_is_refused_with_json_diagnostics() {
    let out = tmp("asm");
    let o = lh(
        &[
            "translate",
            "--no-lean",
            "--message-format",
            "json",
            "--fn",
            "with_asm",
            "--llbc",
            &llbc("r2_fixtures.llbc"),
        ],
        &out,
    );
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let ds = json_lines(&o);
    let d = ds
        .iter()
        .find(|d| d["charon_ctor"] == "StatementKind::InlineAsm")
        .expect("an InlineAsm diagnostic");
    assert_eq!(d["stage"], "translate");
    assert_eq!(d["fn"], "r2_fixtures::with_asm");
    assert!(
        d["span"]
            .as_str()
            .is_some_and(|s| s.starts_with("src/lib.rs:")),
        "{d}"
    );
    assert!(
        d["message"]
            .as_str()
            .is_some_and(|m| m.contains("unsupported")),
        "{d}"
    );
    assert_eq!(d["doc"], "rust/docs/translator.md#unsupported");
    assert!(
        !out.join("r2_fixtures/Image/with_asm.lean").exists(),
        "no image for a refused function"
    );
}

// @tg: verifies:: [[openspec:rs-translator#Integer constants#An integer constant becomes its literal]]
// @tg: verifies:: [[openspec:rs-translator#Integer constants#Statics and computed constants are refused]]
#[test]
fn integer_constants_are_literals_and_other_globals_are_refused() {
    let out = tmp("consts");
    let o = lh(
        &[
            "translate",
            "--no-lean",
            "--message-format",
            "json",
            "--llbc",
            &llbc("r4_consts.llbc"),
        ],
        &out,
    );
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let ds = json_lines(&o);
    for f in ["with_computed_const", "with_static"] {
        assert!(
            ds.iter().any(|d| d["charon_ctor"] == "PlaceKind::Global"
                && d["fn"] == format!("r2_fixtures::{f}")),
            "{f}: {ds:?}"
        );
        assert!(
            !out.join(format!("r2_fixtures/Image/{f}.lean")).exists(),
            "no image for {f}"
        );
    }
    assert!(
        !ds.iter().any(|d| d["fn"] == "r2_fixtures::with_const"),
        "{ds:?}"
    );
    let image = std::fs::read_to_string(out.join("r2_fixtures/Image/with_const.lean"))
        .expect("an image for with_const");
    // 65521 = 0xFFF1, least significant bit first, then 16 zero bits
    let bits: String = (0..32)
        .map(|i| format!("(.bc .k{} ", (65521_u32 >> i) & 1))
        .collect();
    assert!(image.contains(&bits), "{image}");
}

// @tg: verifies:: [[openspec:rs-translator#Unsupported constructs fail closed#Still-generic item is refused]]
#[test]
fn still_generic_item_is_refused() {
    let out = tmp("generic");
    let o = lh(
        &[
            "check",
            "--message-format",
            "json",
            "--llbc",
            &llbc("r2_generic.llbc"),
        ],
        &out,
    );
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let ds = json_lines(&o);
    assert!(
        ds.iter().any(
            |d| d["message"] == "generic item not monomorphised: r2_fixtures::ident"
                && d["span"]
                    .as_str()
                    .is_some_and(|s| s.starts_with("src/lib.rs:"))
        ),
        "{ds:?}"
    );
}

// @tg: verifies:: [[openspec:rs-translator#Lean image output#Image of incr elaborates]]
#[test]
fn image_of_incr_elaborates_and_is_deterministic() {
    let (a, b) = (tmp("incr-a"), tmp("incr-b"));
    for out in [&a, &b] {
        let o = lh(
            &[
                "translate",
                "--fn",
                "incr",
                "--llbc",
                &llbc("s5_conformance.llbc"),
            ],
            out,
        );
        assert!(o.status.success(), "{}", text(&o));
    }
    let img = |d: &Path| std::fs::read(d.join("s5_conformance/Image/incr.lean")).expect("image");
    assert_eq!(img(&a), img(&b), "two runs give byte-identical images");
    let s = String::from_utf8(img(&a)).expect("utf-8");
    assert!(
        s.contains("def incr.table : LambdaHoare.Rust.Llbc.Fntable"),
        "{s}"
    );
    assert!(s.contains("def incr.id : LambdaHoare.Rust.Llbc.Num"), "{s}");
    assert!(s.contains("def incr.image : LambdaHoare.Rust.Image"), "{s}");
}

// @tg: verifies:: [[openspec:rs-contracts#Specs read from Charon's output#Attributes found in Charon's output]]
#[test]
fn attributes_found_in_charons_output() {
    let out = tmp("get");
    let o = lh(
        &[
            "check",
            "--fn",
            "get",
            "--llbc",
            &llbc("s5_conformance.llbc"),
        ],
        &out,
    );
    let t = text(&o);
    assert!(o.status.success(), "{t}");
    assert!(
        t.contains("s5_conformance::get requires: i < xs.len()"),
        "{t}"
    );
    assert!(
        t.contains("s5_conformance::get ensures: result == xs[i]"),
        "{t}"
    );
}

// @tg: verifies:: [[openspec:rs-contracts#Specs read from Charon's output#Macro-generated function is refused]]
#[test]
fn macro_generated_function_is_refused() {
    let out = tmp("macro");
    let o = lh(
        &[
            "check",
            "--message-format",
            "json",
            "--fn",
            "made_by_macro",
            "--llbc",
            &llbc("r2_fixtures.llbc"),
        ],
        &out,
    );
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    assert!(
        json_lines(&o).iter().any(|d| d["message"]
            == "specs on macro-generated items are not supported"
            && d["span"]
                .as_str()
                .is_some_and(|s| s.starts_with("src/lib.rs:"))),
        "{}",
        text(&o)
    );
}

// @tg: verifies:: [[openspec:rs-contracts#Spec expression language#Unknown identifier is an error]]
#[test]
fn unknown_identifier_in_a_spec() {
    let out = tmp("name");
    let o = lh(
        &[
            "check",
            "--message-format",
            "json",
            "--fn",
            "bad_name",
            "--llbc",
            &llbc("r2_fixtures.llbc"),
        ],
        &out,
    );
    assert_eq!(o.status.code(), Some(1));
    let ds = json_lines(&o);
    let d = ds
        .iter()
        .find(|d| d["stage"] == "spec")
        .expect("a spec diagnostic");
    assert_eq!(
        d["message"],
        "unknown name n in lh::requires; the parameters are xs, i"
    );
    assert!(
        d["span"]
            .as_str()
            .is_some_and(|s| s.contains("lh::requires, column 1")),
        "{d}"
    );
}

// @tg: verifies:: [[openspec:rs-contracts#Lean escape hatch#Ill-typed raw Lean is reported at its span]]
#[test]
fn ill_typed_raw_lean_is_reported_at_its_span() {
    let out = tmp("lean");
    let o = lh(
        &[
            "translate",
            "--message-format",
            "json",
            "--fn",
            "bad_lean",
            "--llbc",
            &llbc("r2_fixtures.llbc"),
        ],
        &out,
    );
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let ds = json_lines(&o);
    let d = ds
        .iter()
        .find(|d| d["stage"] == "spec")
        .expect("a spec diagnostic");
    assert_eq!(d["message"], "the contract does not elaborate");
    let span = d["span"].as_str().unwrap_or("");
    assert!(
        span.starts_with("src/lib.rs:")
            && span.contains("lh::requires_lean")
            && span.contains("error"),
        "{d}"
    );
}

// @tg: verifies:: [[openspec:rs-contracts#Spec attributes are inert on stable#Annotated crate builds on stable]]
#[test]
fn annotated_crate_builds_on_stable() {
    let o = Command::new("cargo")
        .args(["build", "-q"])
        .current_dir(root().join("rust/examples/s5"))
        .output()
        .expect("cargo runs");
    assert!(o.status.success(), "{}", text(&o));
}

// @tg: verifies:: [[openspec:rs-std-contracts#Path mapping]]
#[test]
fn opaque_calls_are_recorded_with_path_caller_and_span() {
    let out = tmp("opaques");
    let o = lh(
        &[
            "translate",
            "--no-lean",
            "--llbc",
            &llbc("r4_fixtures.llbc"),
        ],
        &out,
    );
    assert!(o.status.success(), "{}", text(&o));
    for f in [
        "push2",
        "unwrap_it",
        "add_or",
        "expect_it",
        "all",
        "has",
        "e",
        "n",
        "views",
    ] {
        let rel = format!("r4_fixtures/Image/{f}.lean");
        let new = std::fs::read_to_string(out.join(&rel)).expect("an image");
        let committed = std::fs::read_to_string(root().join("rust/out").join(&rel)).expect("image");
        assert_eq!(new, committed, "{rel} is stale: run `cargo lh translate`");
    }
    let push2 = std::fs::read_to_string(out.join("r4_fixtures/Image/push2.lean")).expect("image");
    assert!(
        push2.contains(
            "{ id := 9, path := \"alloc::vec::Vec::<T>::push\", types := [\"u32\"],\n    \
             caller := \"r4_fixtures::push2\", span := \"src/lib.rs:5:4\" }"
        ),
        "{push2}"
    );
}

/// The names of the `pub fn`s of a crate's sources, tests left out.
fn pub_fns(krate: &str) -> Vec<String> {
    let src = root().join("rust/case-studies").join(krate).join("src");
    let mut names = Vec::new();
    for f in std::fs::read_dir(src).expect("sources") {
        let text = std::fs::read_to_string(f.expect("entry").path()).expect("source");
        let code = text.split("#[cfg(test)]").next().unwrap_or_default();
        for l in code.lines().map(str::trim_start) {
            let rest = l
                .strip_prefix("pub fn ")
                .or_else(|| l.strip_prefix("pub const fn "));
            if let Some(name) = rest.and_then(|r| r.split(['(', '<']).next()) {
                names.push(name.to_owned());
            }
        }
    }
    names
}

// @tg: verifies:: [[openspec:rs-std-contracts#Crate case studies#Unsupported function is reported, not hidden]]
#[test]
fn case_study_reports_list_every_public_function() {
    for (krate, proved, total) in [("adler32", 5, 8), ("adler2", 3, 6)] {
        let dir = root().join("rust/case-studies").join(krate);
        let report = std::fs::read_to_string(dir.join("REPORT.md")).expect("REPORT.md");
        let fns = pub_fns(krate);
        assert_eq!(fns.len(), total, "{krate}: {fns:?}");
        let row = |f: &str| {
            report
                .lines()
                .find(|l| {
                    l.starts_with(&format!("| `{f}`")) || {
                        l.starts_with("| `") && l.contains(&format!("::{f}`"))
                    }
                })
                .map(str::to_owned)
        };
        let mut done = 0;
        for f in &fns {
            let r = row(f).unwrap_or_else(|| panic!("{krate}: REPORT.md has no row for {f}"));
            let is_done = r.contains(&format!("| `{f}_holds` |"));
            assert!(is_done || r.contains("| not done | "), "{r}");
            done += usize::from(is_done);
        }
        assert_eq!(done, proved, "{krate}");
        let head = format!("## Public functions: {proved} of {total} proved");
        assert!(report.contains(&head), "{krate}: {head}");
    }
}

#[test]
fn adler2_refusals_are_the_reported_ones() {
    let out = tmp("adler2");
    let args = ["translate", "--no-lean", "--message-format", "json"];
    let llbc = llbc("adler2.llbc");
    let o = lh(&[&args[..], &["--llbc", &llbc]].concat(), &out);
    assert_eq!(o.status.code(), Some(1), "{}", text(&o));
    let ds = json_lines(&o);
    let report = std::fs::read_to_string(root().join("rust/case-studies/adler2/REPORT.md"))
        .expect("REPORT.md");
    for f in ["write_slice", "adler32_slice"] {
        let fd = format!("adler2::{f}");
        let ctors: std::collections::BTreeSet<_> = ds
            .iter()
            .filter(|d| d["fn"] == fd.as_str())
            .filter_map(|d| d["charon_ctor"].as_str())
            .collect();
        assert_eq!(
            ctors.into_iter().collect::<Vec<_>>(),
            ["CastKind::Unsize", "PlaceKind::Global"],
            "{f}"
        );
        assert!(!out.join(format!("adler2/Image/{f}.lean")).exists());
    }
    assert!(report.contains("`PlaceKind::Global`") && report.contains("`CastKind::Unsize`"));
}
