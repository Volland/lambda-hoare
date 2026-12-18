#!/usr/bin/env python3
# @tg: implements:: [[openspec:rs-conformance#Differential conformance against rustc and Miri]]
# @tg: implements:: [[openspec:rs-translator#Translation conformance]]
# @tg: implements:: [[openspec:rs-contracts#Generated contracts are checked against the source spec]]
"""Differential conformance of the LLBC semantics and R2's translator against rustc and Miri.

Each function of `rust/examples/s5` that R2 translated (rust/out/s5_conformance/images.json) runs,
on inputs drawn from a seeded domain (small values, type boundaries and the function's constants,
then seeded random values, 214 per function), three ways: natively (debug profile, overflow checks
on), under `cargo miri run`, and through the signature on the translated image (the compiled
`lh-rs batch`, the `#lh_rs_run` engine). Outcomes are compared as `returned <value>` or
`panicked <kind>`. Functions without a translated image fall back to R1's hand-built images.

Spec conformance (R2): every quantifier-free `lh::requires`/`lh::ensures` clause is evaluated in Rust
(the generated `spec_eval.rs`) and in Lean (`decide` on the clause's `Spec` in `Check.lean`) on the
same entry and exit values; quantified and `_lean` clauses are listed for review.

Any disagreement is printed and the run fails; the reference wins (fix the clauses, add a file to
regressions/). Agreement is not adequacy: the report says so.

  python3 -I rust/tests/conformance/run.py [--seed N] [--n K] [--sig FILE] [--images DIR]
      [--no-miri] [--no-specs] [--only FN] [--out bench/results/R2-conformance.json]

--n K draws K inputs per function instead of 214 (CI runs a short, Miri-free sample).
--sig runs the signature in FILE, --images the translation in DIR (mutation tests). Needs cargo,
the nightly toolchain with Miri named in MIRI_TOOLCHAIN (default nightly-2026-11-25) and a built
rust/ Lake package (`lake build lh-rs`).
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
USIZE = [0, 1, 2, 3, 2**63, 2**64 - 2, 2**64 - 1]
U128 = [0, 1, 2, 2**64 - 1, 2**64, 2**127, 2**128 - 6, 2**128 - 5, 2**128 - 1]
IMAGES = RUST / "out" / "s5_conformance"


def slices(rng, vals=U32, rand=lambda rng: rng.randrange(2**32)):
    out = [[]] + [[a] for a in vals] + [[a, b] for a in vals for b in vals]
    while len(out) < 400:
        out.append([rng.choice(vals + [rand(rng)]) for _ in range(rng.randrange(3, 6))])
    return out


def ret(t):
    """The `lh` outcome of a function returning a `t`: `returned <value>`."""
    return lambda out: out.split(" | ")[0].replace(f"v_int {t} ", "")


def rs(xs, t):
    return f"&{list(xs)}[..]" if xs else f"&[0{t}; 0][..]"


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
    "get": dict(
        domain="0..3 ∪ boundaries, indices 0..4 ∪ boundaries",
        inputs=lambda rng: [(xs, i) for xs in slices(rng)[:60] for i in [0, 1, 2, 3, 2**64 - 1]][:300],
        rust=lambda xs, i: f"format!(\"returned {{}}\", get({rs(xs, 'u32')}, std::hint::black_box({i})))",
        image=lambda xs, i: (None, G.L(["(v_sborrow z rp_nil)", G.I("usize", i)]), G.st([G.sloan_caller(xs)], 1)),
        lh=ret("u32")),
    "max_index": dict(
        domain="-3..3 ∪ boundaries",
        inputs=lambda rng: [(xs,) for xs in slices(rng, I32, lambda rng: rng.randrange(-2**31, 2**31))],
        rust=lambda xs: f"format!(\"returned {{}}\", max_index({rs(xs, 'i32')}))",
        image=lambda xs: (None, G.L(["(v_sborrow z rp_nil)"]), G.st([G.sloan_caller(xs, "i32")], 1)),
        lh=ret("usize")),
    "big": dict(
        domain="u128 boundaries ∪ constants",
        inputs=lambda rng: [(a,) for a in U128] + [(rng.randrange(2**128),) for _ in range(400)],
        rust=lambda a: f"format!(\"returned {{}}\", big({a}))",
        image=lambda a: (None, G.L([G.I("u128", a)]), G.st()),
        lh=ret("u128")),
    "mid": dict(
        domain="0..3 ∪ boundaries",
        inputs=lambda rng: [(a, b) for a in USIZE for b in USIZE] + [(rng.randrange(2**64), rng.randrange(2**64))
                                                                    for _ in range(400)],
        rust=lambda a, b: f"format!(\"returned {{}}\", mid({a}, std::hint::black_box({b})))",
        image=lambda a, b: (None, G.L([G.I("usize", a), G.I("usize", b)]), G.st()),
        lh=ret("usize")),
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


def native(calls, miri, spec=False):
    WORK.mkdir(parents=True, exist_ok=True)
    (WORK / "src").mkdir(exist_ok=True)
    (WORK / "Cargo.toml").write_text(
        "[package]\nname = \"lh-conformance\"\nversion = \"0.0.0\"\nedition = \"2024\"\npublish = false\n\n"
        f"[dependencies]\ns5-conformance = {{ path = \"{RUST / 'examples' / 's5'}\" }}\n\n"
        "[profile.dev]\noverflow-checks = true\n\n[workspace]\n")
    body = "".join(f"    println!(\"{{}}\", run(|| {c}));\n" for c in calls)
    head = MAIN.replace("use s5_conformance::*;", "mod spec_eval;\nuse s5_conformance::*;") if spec else MAIN
    (WORK / "src" / "main.rs").write_text(head + body + "}\n")
    cmd = ["cargo", f"+{MIRI}", "miri", "run", "-q"] if miri else ["cargo", "run", "-q"]
    env = dict(os.environ, MIRIFLAGS="-Zmiri-disable-isolation") if miri else None
    r = subprocess.run(cmd, cwd=WORK, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed:\n{r.stderr[-2000:]}")
    return r.stdout.rstrip("\n").split("\n")


def lh(goals, sig):
    """Runs the goals through the compiled `lh-rs batch` (the signature, or LH_RS_SIG's file)."""
    WORK.mkdir(parents=True, exist_ok=True)
    inp, out = WORK / "lh-batch.in", WORK / "lh-batch.out"
    inp.write_text("".join("\t".join(g) + "\n" for g in goals))
    exe = RUST / ".lake" / "build" / "bin" / "lh-rs"
    if not exe.exists():
        subprocess.run(["lake", "build", "lh-rs"], cwd=RUST, check=True, capture_output=True)
    env = dict(os.environ, **({"LH_RS_SIG": str(pathlib.Path(sig).resolve())} if sig else {}))
    r = subprocess.run([str(exe), "batch", str(inp), str(out)], cwd=RUST, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        sys.exit(f"lh-rs batch failed:\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return out.read_text().rstrip("\n").split("\n")


def translated(images):
    """The translated images (images.json), by function name; empty when there are none."""
    f = pathlib.Path(images) / "images.json"
    return json.loads(f.read_text())["functions"] if f.exists() else {}


def goal(fn, inp, imgs):
    table, args, entry = FUNCS[fn]["image"](*inp)
    if fn in imgs:
        return (imgs[fn]["table"], G.num(imgs[fn]["id"]), args, entry)
    if table is None:
        sys.exit(f"{fn}: no translated image (run `cargo lh translate` in rust/examples/s5)")
    return (table, "z", args, entry)


# ---- spec conformance --------------------------------------------------------------------------
W = {"i8": 8, "u8": 8, "i16": 16, "u16": 16, "i32": 32, "u32": 32, "i64": 64, "u64": 64,
     "i128": 128, "u128": 128, "isize": 64, "usize": 64}


def lean_int(t, v):
    return f"(.v_int .{t} (bitsN {W[t]} {v % (1 << W[t])}))"


def lean_list(xs):
    out = ".v_nil"
    for x in reversed(xs):
        out = f"(.v_cons {x} {out})"
    return out


def views(params, inp, out):
    """The entry arguments, the result and the `&mut` finals of a run, as Rust and as Lean, or None
    for the post views of a run that did not return."""
    rs_pre, lean_args, fins = [], [], []
    returned = out.startswith("returned ")
    fin = {}
    res = None
    if returned:
        body = out[len("returned "):]
        if "=" in body:
            fin = dict(kv.split("=") for kv in body.split(", "))
        else:
            res = int(body)
    rs_post = []
    for p, v in zip(params, inp):
        k, t = p["kind"].split(" ") if " " in p["kind"] else (p["kind"], None)
        if k == "slice":
            rs_pre.append("&[" + ", ".join(f"{x}i128" for x in v) + "][..]" if v else "&[0i128; 0][..]")
            lean_args.append(f".shr (.v_array {lean_list([lean_int(t, x) for x in v])})")
            rs_post.append(rs_pre[-1])
        elif k in ("int", "shr", "mut"):
            rs_pre.append(f"{v}i128")
            rs_post.append(f"{v}i128")
            lean_args.append({"int": ".val", "shr": ".shr", "mut": ".mut"}[k] + " " + lean_int(t, v))
            if k == "mut":
                f = int(fin.get(p["name"], 0))
                rs_post.append(f"{f}i128")
                fins.append(f"some {lean_int(t, f)}")
        else:
            return None
    return rs_pre, rs_post, lean_args, res, fins, returned


def spec_check(cases, nat, images, specs):
    """Runs each checked clause in Rust and in Lean on every case; returns the disagreements and
    the per-function counts."""
    calls, lean, keys = [], [], []
    for (fn, inp), out in zip(cases, nat):
        s = specs.get(fn)
        if not s:
            continue
        v = views(s["params"], inp, out)
        if v is None:
            continue
        rs_pre, rs_post, lean_args, res, fins, returned = v
        k, t = (s["ret"].split(" ") + [None])[:2]
        for i, c in enumerate(s["clauses"]):
            if not c["checked"] or (c["post"] and not returned):
                continue
            args = "[" + ", ".join(lean_args) + "]"
            if c["post"]:
                rv = lean_int(t, res) if k == "int" else "(.v_adt .z .v_nil)"
                rrs = [f"{res}i128"] if k == "int" else []
                calls.append(f"spec_eval::{fn}__{i}({', '.join(rs_post + rrs)})")
                fs = "[" + ", ".join(fins) + "]" if fins else "List.nil"
                lean.append(f"#eval decide ({fn}.check{i}.post {args} {rv} {fs})")
            else:
                calls.append(f"spec_eval::{fn}__{i}({', '.join(rs_pre)})")
                lean.append(f"#eval decide ({fn}.check{i}.pre {args})")
            keys.append((fn, inp, c, out))
    if not calls:
        return [], {}
    # Rust: the evaluators, compiled with the conformance crate.
    (WORK / "src").mkdir(parents=True, exist_ok=True)
    (WORK / "src" / "spec_eval.rs").write_text((pathlib.Path(images) / "spec_eval.rs").read_text())
    rust_out = cached("spec-rust", [(pathlib.Path(images) / "spec_eval.rs").read_text(), calls],
                      lambda c: native([f"format!(\"{{}}\", {x})" for x in c[1]], False, spec=True))
    # Lean: `decide` on each clause's `Spec`.
    check = (pathlib.Path(images) / "Check.lean").read_text()
    ns_end = check.rindex("end LambdaHoare.Rust.Out.")
    src = check[:ns_end] + "\n".join(lean) + "\n\n" + check[ns_end:]

    def run_lean(_):
        f = WORK / "SpecCheck.lean"
        f.write_text(src)
        r = subprocess.run(["lake", "env", "lean", str(f)], cwd=RUST, capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit(f"spec check failed in Lean:\n{r.stdout[-3000:]}{r.stderr[-2000:]}")
        return [w for w in r.stdout.split() if w in ("true", "false")]
    lean_out = cached("spec-lean", src, run_lean)
    bad, counts = [], {}
    for (fn, inp, c, out), r, l in zip(keys, rust_out, lean_out):
        n = counts.setdefault(fn, {"checks": 0, "agreed": 0})
        n["checks"] += 1
        if r == l:
            n["agreed"] += 1
        else:
            bad.append(f"SPEC DISAGREE {fn}{tuple(inp)} ({out}): {c['attr']}({c['text']}): "
                       f"rust {'ensures' if c['post'] else 'requires'}: {r}; lean {'post' if c['post'] else 'pre'}: {l}")
    return bad, counts


def main(argv):
    seed = int(argv[argv.index("--seed") + 1]) if "--seed" in argv else 0
    sig = argv[argv.index("--sig") + 1] if "--sig" in argv else None
    images = argv[argv.index("--images") + 1] if "--images" in argv else str(IMAGES)
    out = argv[argv.index("--out") + 1] if "--out" in argv else None
    fns = [argv[argv.index("--only") + 1]] if "--only" in argv else list(FUNCS)
    use_miri = "--no-miri" not in argv
    n = int(argv[argv.index("--n") + 1]) if "--n" in argv else N
    imgs = translated(images)
    cases = [(fn, inp) for fn in fns for inp in draw(fn, seed, n)]
    calls = [FUNCS[fn]["rust"](*inp) for fn, inp in cases]
    nat, mir, raw = [], [], []
    sigtext = pathlib.Path(sig).read_text() if sig else (RUST / "elpi" / "lh_rs_sig.elpi").read_text()
    for fn in fns:
        fc = [c for (f, _), c in zip(cases, calls) if f == fn]
        goals = [goal(fn, inp, imgs) for f, inp in cases if f == fn]
        nat += cached("native", fc, lambda c: native(c, False)) if fc else []
        mir += (cached(f"miri-{MIRI}", fc, lambda c: native(c, True)) if use_miri else nat[-len(fc):]) if fc else []
        raw += cached("lh", [sigtext, goals], lambda g: lh(g[1], sig)) if goals else []
    sem = [outcome(FUNCS[fn]["lh"](o)) for (fn, _), o in zip(cases, raw)]
    bad, report = [], {}
    for (fn, inp), n, m, s in zip(cases, nat, mir, sem):
        r = report.setdefault(fn, {"inputs": 0, "agreed": 0, "disagreements": [],
                                   "image": imgs[fn]["file"] if fn in imgs else "scripts/gen-rs-images.py (hand-built)"})
        r["inputs"] += 1
        if n == m == s:
            r["agreed"] += 1
        else:
            line = f"DISAGREE {fn}{tuple(inp)}: rustc: {n}; miri: {m}; lh: {s}"
            r["disagreements"].append(line)
            bad.append(line)
    specs_file = pathlib.Path(images) / "specs.json"
    review = {}
    if "--no-specs" not in argv and specs_file.exists():
        specs = {k: v for k, v in json.loads(specs_file.read_text()).items() if k in fns}
        sbad, counts = spec_check(cases, nat, images, specs)
        bad += sbad
        for fn, c in counts.items():
            report[fn]["spec_checks"] = c
        for fn, s in specs.items():
            review[fn] = [f"{c['attr']}({c['text']})" for c in s["clauses"] if not c["checked"]]
    for line in bad:
        print(line)
    for fn, r in report.items():
        img = f" [image {r['image']}]"
        sc = r.get("spec_checks")
        spec = f"; spec clauses {sc['agreed']}/{sc['checks']} agreed" if sc else ""
        if not r["disagreements"]:
            print(f"{fn}: {r['inputs']} inputs agreed (seed {seed}, domain {FUNCS[fn]['domain']}){spec}{img}; "
                  "no disagreement found; not a proof of adequacy")
        else:
            print(f"{fn}: {len(r['disagreements'])} of {r['inputs']} inputs disagree (seed {seed}){spec}{img}")
    for fn, cs in review.items():
        for c in cs:
            print(f"REVIEW {fn}: {c} is not checked (quantified or raw Lean); its Lean is in "
                  f"{pathlib.Path(images).name}/specs.md")
    if out:
        pathlib.Path(out).write_text(json.dumps(
            {"seed": seed, "miri": MIRI if use_miri else None, "functions": report, "review": review,
             "note": "agreement on these inputs is not a proof of adequacy"}, indent=1) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
