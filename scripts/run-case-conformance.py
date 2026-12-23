#!/usr/bin/env python3
# @tg: implements:: [[openspec:rs-std-contracts#Crate case studies]] {confidence: partial}
"""Conformance of the R4 case studies: the vendored crates against their translated images.

Every public function with an image runs on seeded inputs three ways: the real crate natively, the
real crate under Miri, and the image through the semantics (`lh-rs batch`). A call of `std` in the
image is answered by a trace event with the value the real conversion gives. The states are built
and read through the crates' public functions (`from_value`/`hash`, `from_checksum`/`checksum`),
since their fields are private.

Agreement is evidence on these inputs, not a proof that the image is the crate.

  python3 -I scripts/run-case-conformance.py [--seed N] [--n K] [--no-miri] [--out FILE]
"""
import importlib.util
import json
import os
import pathlib
import random
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
RUST = ROOT / "rust"
WORK = RUST / ".lake" / "case-conformance"
spec = importlib.util.spec_from_file_location("conf", RUST / "tests" / "conformance" / "run.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
G = C.G

MAIN = """use adler2::Adler32;
use adler32::RollingAdler32;
use std::hint::black_box;
use std::panic::{catch_unwind, AssertUnwindSafe};
fn run(f: impl FnOnce() -> u32) -> String {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(h) => format!("{h}"),
        Err(_) => "panicked".into(),
    }
}
fn update(x: u32, b: u8) -> u32 {
    let mut r = RollingAdler32::from_value(x);
    r.update(b);
    r.hash()
}
fn remove(x: u32, n: usize, b: u8) -> u32 {
    let mut r = RollingAdler32::from_value(x);
    r.remove(n, b);
    r.hash()
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
"""


def state(x, t="u32"):
    return f"(v_adt z {G.L([G.I(t, x & 0xffff), G.I(t, x >> 16)])})"


def widen(g, t, x):
    """The event of `u32::from(x)`, a call of function `g`."""
    return f"(ev {G.num(g)} {G.L([G.I(t, x)])} (r_val {G.I('u32', x)}) v_nil)"


def entry(caller, events=()):
    tr = "tr_nil"
    for e in reversed(events):
        tr = f"(tr_cons {e} {tr})"
    return G.st([caller], 1, tr) if caller else G.st((), 0, tr)


def shared(v):
    return G.L(["v_bot", f"(v_sloan (ns_cons z ns_nil) {v})"])


def packed(text):
    """The checksum of a printed state `v_adt 0 [v_int T a, v_int T b]`: `b << 16 | a`."""
    m = re.fullmatch(r"v_adt 0 \[v_int u\d+ (\d+), v_int u\d+ (\d+)\]", text)
    return str(int(m.group(2)) << 16 | int(m.group(1))) if m else text


def result(out):
    return out.split(" | ")[0].removeprefix("returned ")


def number(out):
    return result(out).removeprefix("v_int u32 ")


def final(out):
    return packed(out.split("| caller [v_bot, ")[1].removesuffix("]"))


SHR = G.L(["(v_sborrow z rp_nil)"])
XS = [0, 1, 2, 0xffff, 0x10000, 0xffffffff, 0xfff0fff0, 65520, 65521, 65520 << 16 | 65520, 65521 << 16]
BYTES = [0, 1, 2, 100, 254, 255]
SIZES = [0, 1, 2, 3, 5552, 65520, 65521, 65522, 66000, 70000, 200000, 2**32 - 1, 2**32, 2**63, 2**64 - 1]
word = lambda r: r.choice(XS) if r.random() < .4 else r.randrange(2**32)
byte = lambda r: r.choice(BYTES) if r.random() < .4 else r.randrange(256)
size = lambda r: r.choice(SIZES) if r.random() < .6 else r.randrange(2**17)

# (crate, function): inputs, the call on the real crate, the image's arguments and entry, the answer
FUNCS = {
    ("adler32", "new"): (lambda r: (), lambda: "RollingAdler32::new().hash()",
                         lambda: ("v_nil", entry(None)), lambda o: packed(result(o))),
    ("adler32", "from_value"): (lambda r: (word(r),), lambda x: f"RollingAdler32::from_value({x}).hash()",
                                lambda x: (G.L([G.I("u32", x)]), entry(None)), lambda o: packed(result(o))),
    ("adler32", "hash"): (lambda r: (word(r),), lambda x: f"RollingAdler32::from_value({x}).hash()",
                          lambda x: (SHR, entry(shared(state(x)))), number),
    ("adler32", "update"): (lambda r: (word(r), byte(r)), lambda x, b: f"update({x}, {b})",
                            lambda x, b: (G.L([f"(v_mborrow z {state(x)})", G.I("u8", b)]),
                                          entry(G.MLOAN_CALLER, [widen(7, "u8", b)])), final),
    ("adler32", "remove"): (lambda r: (word(r), size(r), byte(r)),
                            lambda x, n, b: f"remove({x}, black_box({n}), {b})",
                            lambda x, n, b: (G.L([f"(v_mborrow z {state(x)})", G.I("usize", n), G.I("u8", b)]),
                                             entry(G.MLOAN_CALLER, [widen(7, "u8", b)])), final),
    ("adler2", "new"): (lambda r: (), lambda: "Adler32::new().checksum()",
                        lambda: ("v_nil", entry(None)), lambda o: packed(result(o))),
    ("adler2", "default"): (lambda r: (), lambda: "Adler32::default().checksum()",
                            lambda: ("v_nil", entry(None)), lambda o: packed(result(o))),
    ("adler2", "from_checksum"): (lambda r: (word(r),), lambda x: f"Adler32::from_checksum({x}).checksum()",
                                  lambda x: (G.L([G.I("u32", x)]), entry(None)), lambda o: packed(result(o))),
    ("adler2", "checksum"): (lambda r: (word(r),), lambda x: f"Adler32::from_checksum({x}).checksum()",
                             lambda x: (SHR, entry(shared(state(x, "u16")),
                                                   [widen(9, "u16", x >> 16), widen(9, "u16", x & 0xffff)])),
                             number),
}


def native(calls, miri):
    (WORK / "src").mkdir(parents=True, exist_ok=True)
    (WORK / "Cargo.toml").write_text(
        '[package]\nname = "case-conformance"\nversion = "0.0.0"\nedition = "2024"\npublish = false\n\n'
        f'[dependencies]\nadler2 = {{ path = "{RUST / "case-studies" / "adler2"}" }}\n'
        f'adler32 = {{ path = "{RUST / "case-studies" / "adler32"}" }}\n\n'
        "[profile.dev]\noverflow-checks = true\n\n[workspace]\n")
    body = "".join(f'    println!("{{}}", run(|| {c}));\n' for c in calls)
    (WORK / "src" / "main.rs").write_text(MAIN + body + "}\n")
    cmd = ["cargo", f"+{C.MIRI}", "miri", "run", "-q"] if miri else ["cargo", "run", "-q"]
    r = subprocess.run(cmd, cwd=WORK, capture_output=True, text=True, env=dict(os.environ))
    if r.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed:\n{r.stderr[-3000:]}")
    return r.stdout.splitlines()


def semantics(goals, jobs=4):
    """The outcomes of the goals, by `jobs` runs of `lh-rs batch` side by side."""
    WORK.mkdir(parents=True, exist_ok=True)
    exe = RUST / ".lake" / "build" / "bin" / "lh-rs"
    subprocess.run(["lake", "build", "lh-rs"], cwd=RUST, check=True, capture_output=True)
    runs = []
    for k in range(jobs):
        inp, out = WORK / f"batch{k}.in", WORK / f"batch{k}.out"
        # every jobs-th goal, so that the slow functions are spread evenly
        inp.write_text("".join("\t".join(g) + "\n" for g in goals[k::jobs]))
        out.unlink(missing_ok=True)
        runs.append((out, subprocess.Popen([str(exe), "batch", str(inp), str(out)], cwd=RUST,
                                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)))
    res = [None] * len(goals)
    for k, (out, p) in enumerate(runs):
        text, _ = p.communicate()
        if p.returncode != 0:
            sys.exit(f"lh-rs batch failed:\n{text[-3000:]}")
        lines = out.read_text().splitlines()
        if len(lines) != len(goals[k::jobs]):
            sys.exit(f"lh-rs batch: {len(lines)} outcomes for {len(goals[k::jobs])} goals")
        res[k::jobs] = lines
    return res


def main(argv):
    seed, n, miri, out = 0, 200, True, None
    it = iter(argv)
    for a in it:
        if a == "--seed":
            seed = int(next(it))
        elif a == "--n":
            n = int(next(it))
        elif a == "--no-miri":
            miri = False
        elif a == "--out":
            out = pathlib.Path(next(it))
        else:
            sys.exit(__doc__)
    images = {c: json.loads((RUST / "out" / c / "images.json").read_text())["functions"]
              for c in ("adler32", "adler2")}
    cases = []
    for key, f in FUNCS.items():
        rng = random.Random(f"{key}:{seed}")
        cases += [(key, inp) for inp in sorted({f[0](rng) for _ in range(n)})]
    calls = [FUNCS[k][1](*i) for k, i in cases]
    goals = []
    for (c, f), i in cases:
        args, st = FUNCS[c, f][2](*i)
        goals.append((images[c][f]["table"], G.num(images[c][f]["id"]), args, st))
    raw = semantics(goals)
    sem = [FUNCS[k][3](o) if o.startswith("returned") else o.split(" ")[0] for (k, _), o in zip(cases, raw)]
    runs = {"native": native(calls, False)}
    if miri:
        runs["Miri"] = native(calls, True)
    counts, bad = {}, []
    for name, got in [("semantics", sem), *runs.items()]:
        if len(got) != len(cases):
            sys.exit(f"{name}: {len(got)} outcomes for {len(cases)} cases")
    for j, (k, i) in enumerate(cases):
        name = "::".join(k)
        counts[name] = counts.get(name, 0) + 1
        for ref, got in runs.items():
            if got[j] != sem[j]:
                bad.append(f"{name}{i}: {ref} gives {got[j]}, the semantics {sem[j]} ({raw[j][:120]})")
    for b in bad[:20]:
        print(b)
    print(f"case-study conformance: {len(cases)} cases of {len(counts)} functions, {len(bad)} disagreements "
          f"(seed {seed}, {' and '.join(runs)}); tested on these inputs, not proved")
    if out:
        out.write_text(json.dumps({"seed": seed, "miri": C.MIRI if miri else None, "cases": counts,
                                   "disagreements": bad}, indent=1, sort_keys=True) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
