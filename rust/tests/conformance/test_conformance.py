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
    ok &= check(code == 0 and "div: 6 inputs agreed (seed 0, domain -3..3 ∪ boundaries ∪ constants); no disagreement "
                "found; not a proof of adequacy" in out, "an agreeing run says it is not a proof of adequacy")
    if "--full" in sys.argv:
        # @tg: verifies:: [[openspec:rs-conformance#Differential conformance against rustc and Miri#All three S5 functions agree]]
        rep = json.loads((ROOT / "bench" / "results" / "R1-conformance.json").read_text())
        ok &= check(rep["seed"] == 0 and bool(rep["miri"]), "the recorded run used seed 0 and Miri")
        for fn in ("sum_slice", "get_or_zero", "incr"):
            f = rep["functions"][fn]
            ok &= check(f["inputs"] >= 200 and f["agreed"] == f["inputs"],
                        f"{fn}: {f['agreed']} of {f['inputs']} inputs agree natively, under Miri and in the semantics")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
