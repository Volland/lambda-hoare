#!/usr/bin/env python3
"""Scenario tests of the conformance runner (rust/tests/conformance/run.py).

  python3 -I rust/tests/conformance/test_conformance.py          short runs, no Miri
  python3 -I rust/tests/conformance/test_conformance.py --full   also check the recorded seed-0 run
"""
import json
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SIG = ROOT / "rust" / "elpi" / "lh_rs_sig.elpi"
ELPI = ROOT / "rust" / "elpi"
LLBC = ROOT / "rust" / "tests" / "charon" / "s5_conformance.llbc"


def translate_with(d, fname, good, wrong, fns):
    """Translates LLBC's `fns` with a mutated copy of rust/elpi (`good` replaced by `wrong` in
    `fname`) into d/out; returns the images directory."""
    import os
    import shutil
    elpi = pathlib.Path(d) / "elpi"
    shutil.copytree(ELPI, elpi)
    src = (elpi / fname).read_text()
    assert good in src, f"{fname} has no {good!r}"
    (elpi / fname).write_text(src.replace(good, wrong))
    env = dict(os.environ, LH_RS_ELPI=str(elpi), LH_OUT_DIR=str(pathlib.Path(d) / "out"), LH_HOME=str(ROOT))
    exe = ROOT / "rust" / "target" / "debug" / "cargo-lh"
    if not exe.exists():
        subprocess.run(["cargo", "build", "-q", "-p", "cargo-lh"], cwd=ROOT / "rust", check=True)
    args = [str(exe), "lh", "translate", "--no-lean", "--llbc", str(LLBC)] + [a for f in fns for a in ("--fn", f)]
    subprocess.run(args, env=env, capture_output=True, text=True)
    return pathlib.Path(d) / "out" / "s5_conformance"


def run(*args):
    r = subprocess.run([sys.executable, "-I", str(HERE / "run.py"), *args], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    return cond


def main() -> int:
    ok = True
    # @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#Reference wins on a disagreement]]
    with tempfile.TemporaryDirectory() as d:
        bad = pathlib.Path(d) / "sig.elpi"
        src = SIG.read_text()
        good = ("binop_add_unsigned : iadd sg_u A B (ar_ok R) <- addc k0 A B R k0.\n"
                "binop_add_unsigned_overflow : iadd sg_u A B (ar_ovf R) <- addc k0 A B R k1.")
        wrong = ("binop_add_unsigned : iadd sg_u A B (ar_ok R) <- addc k0 A B R C <- msb R k0.\n"
                 "binop_add_unsigned_overflow : iadd sg_u A B (ar_ovf R) <- addc k0 A B R C <- msb R k1.")
        ok &= check(good in src, "the signature has the unsigned add clauses the mutation replaces")
        bad.write_text(src.replace(good, wrong))
        code, out = run("--only", "incr", "--n", "0", "--no-miri", "--sig", str(bad))
        ok &= check(code == 1, "comparing with 2^(W-1) fails the run on regressions/incr_2147483648.json")
        ok &= check("DISAGREE incr(2147483648,)" in out and "rustc: returned x=2147483649" in out
                    and "lh: panicked fk_overflow" in out, "printing the input, rustc: returned and lh: panicked fk_overflow")
    code, out = run("--only", "incr", "--n", "0", "--no-miri")
    ok &= check(code == 0, "the committed signature agrees with rustc on the regression")
    # @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#Nothing found is not adequacy]]
    code, out = run("--only", "div", "--n", "6", "--no-miri")
    ok &= check(code == 0 and "div: 6 inputs agreed (seed 0, domain -3..3 ∪ boundaries ∪ constants)" in out
                and "no disagreement found; not a proof of adequacy" in out,
                "an agreeing run says it is not a proof of adequacy")
    # @tg: verifies:: [[openspec:rs-translator#Translation conformance#Reference wins against a translator bug]]
    with tempfile.TemporaryDirectory() as d:
        # With overflow checks on, Charon emits `hi - lo` as a call to `sub_with_overflow`, not as
        # `BinOp::Sub`: the clause that maps that intrinsic is the one to break.
        good = 'lh.rs.builtin ["core", "intrinsics", "sub_with_overflow"] llbc.bi_subo.'
        imgs = translate_with(d, "lh_rs_translate.elpi", good, good.replace("bi_subo", "bi_addo"), ["mid"])
        code, out = run("--only", "mid", "--n", "0", "--no-miri", "--no-specs", "--images", str(imgs))
        ok &= check(code == 1, "a translator mapping checked subtraction to an addition fails the run on "
                    "regressions/mid_1_3.json")
        ok &= check("DISAGREE mid(1, 3): rustc: returned 2" in out and "lh: returned 3" in out,
                    "printing rustc: returned 2 and the lh outcome")
    code, out = run("--only", "mid", "--n", "0", "--no-miri")
    ok &= check(code == 0 and "image rust/out/s5_conformance/Image/mid.lean" in out,
                "the committed translator agrees on the regression, and the report names the image file")
    # @tg: verifies:: [[openspec:rs-contracts#Generated contracts are checked against the source spec#A mistranslated comparison is caught]]
    with tempfile.TemporaryDirectory() as d:
        imgs = translate_with(d, "lh_rs_spec.elpi", 'sp.cmp "<=" " ≤ ".', 'sp.cmp "<=" " < ".', ["max_index"])
        code, out = run("--only", "max_index", "--n", "0", "--no-miri", "--images", str(imgs))
        ok &= check(code == 1, "a spec translator mapping <= to < fails the run on regressions/max_index_1_1.json")
        ok &= check("SPEC DISAGREE max_index([1, 1],)" in out and "rust ensures: true; lean post: false" in out,
                    "printing the input, rust ensures: true and lean post: false")
    # @tg: verifies:: [[openspec:rs-contracts#Generated contracts are checked against the source spec#Quantified spec shown for review]]
    code, out = run("--only", "max_index", "--n", "0", "--no-miri")
    ok &= check(code == 0 and "REVIEW max_index: lh::ensures(forall(|j: usize| j < xs.len() ==> xs[j] <= xs[result]))"
                in out, "the quantified clause is listed for review, with its source text")
    specs = (ROOT / "rust" / "out" / "s5_conformance" / "specs.md").read_text()
    ok &= check("**review**: `lh::ensures(forall(|j: usize| j < xs.len() ==> xs[j] <= xs[result]))`" in specs
                and "∀ j : Int" in specs, "specs.md shows it beside the generated Lean post")
    if "--full" in sys.argv:
        # @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#All three S5 functions agree]]
        rep = json.loads((ROOT / "bench" / "results" / "R1-conformance.json").read_text())
        ok &= check(rep["seed"] == 0 and bool(rep["miri"]), "the recorded run used seed 0 and Miri")
        for fn in ("sum_slice", "get_or_zero", "incr"):
            f = rep["functions"][fn]
            ok &= check(f["inputs"] >= 200 and f["agreed"] == f["inputs"],
                        f"{fn}: {f['agreed']} of {f['inputs']} inputs agree natively, under Miri and in the semantics")
        # @tg: verifies:: [[openspec:rs-translator#Translation conformance#Translated images agree with rustc and Miri]]
        rep = json.loads((ROOT / "bench" / "results" / "R2-conformance.json").read_text())
        ok &= check(rep["seed"] == 0 and bool(rep["miri"]), "R2's recorded run used seed 0 and Miri")
        for fn in ("sum_slice", "get_or_zero", "incr"):
            f = rep["functions"][fn]
            ok &= check(f["inputs"] >= 200 and f["agreed"] == f["inputs"] and f["image"].startswith("rust/out/"),
                        f"{fn}: {f['agreed']} of {f['inputs']} agree on the translated image {f['image']}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
