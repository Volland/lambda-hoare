#!/usr/bin/env python3
# @tg: implements:: [[openspec:rs-conformance#Differential conformance against rustc and Miri]]
"""Differential conformance of the LLBC semantics against rustc and Miri.

For each function with a hand-built image (sum_slice, get_or_zero, incr, div), the runner draws
inputs from a seeded domain (small values, type boundaries and the function's constants, then
seeded random values, 214 per function), and runs each input three ways: natively (debug profile,
overflow checks on), under `cargo miri run`, and through the signature (the `#lh_rs_run` engine,
`LambdaHoare.Rust.Run.batch`). Outcomes are compared as `returned <value>` or
`panicked <kind>`. Any disagreement is printed and the run fails; the reference wins (fix the
clauses, add a file to regressions/). Agreement is not adequacy: the report says so.

  python3 -I rust/tests/conformance/run.py [--seed N] [--n K] [--sig FILE] [--no-miri] [--only FN]
      [--out bench/results/R1-conformance.json]

--n K draws K inputs per function instead of 214 (CI runs a short, Miri-free sample: a run of the
signature takes 2 to 3 s).

--sig runs the signature in FILE instead (mutation tests). Needs cargo, the nightly toolchain with
Miri named in MIRI_TOOLCHAIN (default nightly-2026-11-25) and a built rust/ Lake package.
"""
import importlib.util
import json
import os
import pathlib
import random
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[3]
RUST = ROOT / "rust"
WORK = RUST / ".lake" / "conformance"
REG = pathlib.Path(__file__).resolve().parent / "regressions"
N = 214
MIRI = os.environ.get("MIRI_TOOLCHAIN", "nightly-2026-11-25")

spec = importlib.util.spec_from_file_location("images", ROOT / "scripts" / "gen-rs-images.py")
G = importlib.util.module_from_spec(spec)
spec.loader.exec_module(G)

U32 = [0, 1, 2, 3, 2**31 - 1, 2**31, 2**32 - 2, 2**32 - 1]
I32 = [-3, -2, -1, 0, 1, 2, 3, -2**31, -2**31 + 1, 2**31 - 2, 2**31 - 1]


def slices(rng):
    out = [[]] + [[a] for a in U32] + [[a, b] for a in U32 for b in U32]
    while len(out) < 400:
        out.append([rng.choice(U32 + [rng.randrange(2**32)]) for _ in range(rng.randrange(3, 6))])
    return out


FUNCS = {
    "sum_slice": dict(
        domain="0..3 ∪ boundaries",
        inputs=lambda rng: [(xs,) for xs in slices(rng)],
        rust=lambda xs: f"format!(\"returned {{}}\", sum_slice(&{list(xs)}[..]))".replace("[]", "[0u32; 0]"),
        image=lambda xs: (G.IMAGES["sum_slice"]["table"], G.L(["(v_sborrow z rp_nil)"]),
                          G.st([G.sloan_caller(xs)], 1)),
        lh=lambda out: out.split(" | ")[0].replace("v_int u32 ", "")),
    "get_or_zero": dict(
        domain="0..3 ∪ boundaries",
        inputs=lambda rng: [(None,)] + [(x,) for x in U32] + [(rng.randrange(2**32),) for _ in range(400)],
        rust=lambda o: f"format!(\"returned {{}}\", get_or_zero({'None' if o is None else f'Some({o})'}))",
        image=lambda o: (G.IMAGES["goz_none"]["table"],
                         G.L(["(v_adt z v_nil)" if o is None else f"(v_adt (s z) {G.L([G.I('u32', o)])})"]), G.st()),
        lh=lambda out: out.split(" | ")[0].replace("v_int u32 ", "")),
    "incr": dict(
        domain="0..3 ∪ boundaries",
        inputs=lambda rng: [(x,) for x in U32] + [(rng.randrange(2**32),) for _ in range(400)],
        rust=lambda x: f"{{ let mut x = {x}u32; incr(&mut x); format!(\"returned x={{}}\", x) }}",
        image=lambda x: (G.IMAGES["incr_41"]["table"], G.L([f"(v_mborrow z {G.I('u32', x)})"]),
                         G.st([G.MLOAN_CALLER], 1)),
        lh=lambda out: ("returned x=" + out.split("| caller [v_bot, ")[1].rstrip("]").replace("v_int u32 ", ""))
        if out.startswith("returned") else out),
    "div": dict(
        domain="-3..3 ∪ boundaries ∪ constants",
        inputs=lambda rng: [(a, b) for a in I32 for b in I32] + [(rng.randrange(-2**31, 2**31),
                                                                 rng.choice(I32 + [rng.randrange(-2**31, 2**31)]))
                                                                for _ in range(400)],
        rust=lambda a, b: f"format!(\"returned {{}}\", div({a}, std::hint::black_box({b})))",
        image=lambda a, b: (G.IMAGES["div_7_2"]["table"], G.L([G.I("i32", a), G.I("i32", b)]), G.st()),
        lh=lambda out: out.split(" | ")[0].replace("v_int i32 ", "")),
}


def outcome(line):
    """An outcome line of the semantics without the rule it names (`panicked fk_x (rule r)`)."""
    return line.split(" (rule ")[0]


def draw(fn, seed, n=N):
    rng = random.Random(f"{fn}:{seed}")
    seen, out = set(), []
    for inp in FUNCS[fn]["inputs"](rng):
        if len(out) >= n:
            break
        key = json.dumps(list(inp))
        if key not in seen:
            seen.add(key)
            out.append(inp)
    for f in sorted(REG.glob(f"{fn}_*.json")):
        inp = tuple(json.loads(f.read_text())["input"])
        if json.dumps(list(inp)) not in seen:
            out.append(inp)
    return out


MAIN = """#![allow(unused_imports)]
use s5_conformance::*;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Mutex;
static MSG: Mutex<String> = Mutex::new(String::new());
fn kind(m: &str) -> &'static str {
    if m.contains("index out of bounds") { "fk_bounds" }
    else if m.contains("divide by zero") { "fk_div_zero" }
    else if m.contains("remainder with a divisor of zero") { "fk_rem_zero" }
    else if m.contains("with overflow") { "fk_overflow" }
    else { "other" }
}
fn run(f: impl FnOnce() -> String) -> String {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(s) => s,
        Err(_) => format!("panicked {}", kind(&MSG.lock().unwrap())),
    }
}
fn main() {
    std::panic::set_hook(Box::new(|i| { *MSG.lock().unwrap() = i.to_string(); }));
"""


def cached(kind, items, run):
    """Outputs of `run(items)`, reused from rust/.lake/conformance/cache when the same items (calls or
    goals, and the signature's text for the semantics) were run before."""
    import hashlib
    cache = WORK / "cache"
    cache.mkdir(parents=True, exist_ok=True)
    key = hashlib.sha256(json.dumps([kind, items]).encode()).hexdigest()[:24]
    f = cache / f"{kind}-{key}.json"
    if f.exists():
        return json.loads(f.read_text())
    out = run(items)
    f.write_text(json.dumps(out))
    return out


def native(calls, miri):
    WORK.mkdir(parents=True, exist_ok=True)
    (WORK / "src").mkdir(exist_ok=True)
    (WORK / "Cargo.toml").write_text(
        "[package]\nname = \"lh-conformance\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n"
        f"[dependencies]\ns5-conformance = {{ path = \"{RUST / 'examples' / 's5'}\" }}\n\n"
        "[profile.dev]\noverflow-checks = true\n\n[workspace]\n")
    body = "".join(f"    println!(\"{{}}\", run(|| {c}));\n" for c in calls)
    (WORK / "src" / "main.rs").write_text(MAIN + body + "}\n")
    cmd = ["cargo", f"+{MIRI}", "miri", "run", "-q"] if miri else ["cargo", "run", "-q"]
    env = dict(os.environ, MIRIFLAGS="-Zmiri-disable-isolation") if miri else None
    r = subprocess.run(cmd, cwd=WORK, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed:\n{r.stderr[-2000:]}")
    return r.stdout.rstrip("\n").split("\n")


def lh(goals, sig):
    (RUST / ".lake").mkdir(exist_ok=True)
    (RUST / ".lake" / "lh-batch.in").write_text("".join("\t".join(g) + "\n" for g in goals))
    batch = WORK / "Batch.lean"
    WORK.mkdir(parents=True, exist_ok=True)
    batch.write_text("import LambdaHoareRust\n#eval LambdaHoare.Rust.Run.batch\n")
    env = dict(os.environ, **({"LH_RS_SIG": str(pathlib.Path(sig).resolve())} if sig else {}))
    r = subprocess.run(["lake", "env", "lean", str(batch)], cwd=RUST, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        sys.exit(f"lean batch failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return (RUST / ".lake" / "lh-batch.out").read_text().rstrip("\n").split("\n")


def main(argv):
    seed = int(argv[argv.index("--seed") + 1]) if "--seed" in argv else 0
    sig = argv[argv.index("--sig") + 1] if "--sig" in argv else None
    out = argv[argv.index("--out") + 1] if "--out" in argv else None
    fns = [argv[argv.index("--only") + 1]] if "--only" in argv else list(FUNCS)
    use_miri = "--no-miri" not in argv
    n = int(argv[argv.index("--n") + 1]) if "--n" in argv else N
    cases = [(fn, inp) for fn in fns for inp in draw(fn, seed, n)]
    calls = [FUNCS[fn]["rust"](*inp) for fn, inp in cases]
    nat, mir, raw = [], [], []
    sigtext = pathlib.Path(sig).read_text() if sig else (RUST / "elpi" / "lh_rs_sig.elpi").read_text()
    for fn in fns:
        fc = [c for (f, _), c in zip(cases, calls) if f == fn]
        goals = [(t, "z", a, e) for t, a, e in (FUNCS[fn]["image"](*inp) for f, inp in cases if f == fn)]
        nat += cached("native", fc, lambda c: native(c, False)) if fc else []
        mir += (cached(f"miri-{MIRI}", fc, lambda c: native(c, True)) if use_miri else nat[-len(fc):]) if fc else []
        raw += cached("lh", [sigtext, goals], lambda g: lh(g[1], sig)) if goals else []
    sem = [outcome(FUNCS[fn]["lh"](o)) for (fn, _), o in zip(cases, raw)]
    bad, report = [], {}
    for (fn, inp), n, m, s in zip(cases, nat, mir, sem):
        r = report.setdefault(fn, {"inputs": 0, "agreed": 0, "disagreements": []})
        r["inputs"] += 1
        if n == m == s:
            r["agreed"] += 1
        else:
            line = f"DISAGREE {fn}{tuple(inp)}: rustc: {n}; miri: {m}; lh: {s}"
            r["disagreements"].append(line)
            bad.append(line)
    for line in bad:
        print(line)
    for fn, r in report.items():
        if not r["disagreements"]:
            print(f"{fn}: {r['inputs']} inputs agreed (seed {seed}, domain {FUNCS[fn]['domain']}); "
                  "no disagreement found; not a proof of adequacy")
        else:
            print(f"{fn}: {len(r['disagreements'])} of {r['inputs']} inputs disagree (seed {seed})")
    if out:
        pathlib.Path(out).write_text(json.dumps(
            {"seed": seed, "miri": MIRI if use_miri else None, "functions": report,
             "note": "agreement on these inputs is not a proof of adequacy"}, indent=1) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
