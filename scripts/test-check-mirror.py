#!/usr/bin/env python3
"""Scenario tests of scripts/check-mirror.py on copies of elpi/ and of LHL's sources.

  python3 -I scripts/test-check-mirror.py      (exit 0 when every scenario holds)
"""
import pathlib
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "check-mirror.py"
LHL = ROOT / ".lake" / "packages" / "LHL"


def run(*args):
    r = subprocess.run([sys.executable, "-I", str(SCRIPT), *args], capture_output=True, text=True)
    return r.returncode, r.stdout


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    return cond


def main() -> int:
    ok = True
    # @tg: verifies:: [[openspec:lh-exec#Mirror coverage check#Complete mirror passes]]
    code, out = run()
    ok &= check(code == 0 and out.startswith(
        "BigStep 39/39, evalExpr 11/11, evalBExpr 7/7, evalArgs 2/2, run propagation 10/10"),
        "complete mirror passes")
    # @tg: verifies:: [[openspec:lh-exec#Core syntax in ELPI#Every constructor has an ELPI counterpart]]
    ok &= check(code == 0 and "syntax declarations 79/79" in out,
                "every syntax constructor has one declaration in elpi/lh_ast.elpi")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        # @tg: verifies:: [[openspec:lh-exec#Mirror coverage check#Missing constructor fails]]
        elpi = tmp / "elpi"
        shutil.copytree(ROOT / "elpi", elpi)
        f = elpi / "lh_bigstep.elpi"
        f.write_text("\n".join(l for l in f.read_text().splitlines()
                               if not l.startswith("% BigStep.while_true_ret — ")) + "\n")
        code, out = run("--elpi", str(elpi))
        ok &= check(code == 1 and "missing: BigStep.while_true_ret (Core.lean:L565)" in out.splitlines(),
                    "removed header is reported missing")
        # @tg: verifies:: [[openspec:lh-exec#Mirror coverage check#Line drift is caught]]
        lhl = tmp / "LHL"
        shutil.copytree(LHL / "LHL", lhl / "LHL")
        # the default check also reads LHLConc's CStep (M6), unchanged here
        shutil.copytree(LHL / "concurrency", lhl / "concurrency")
        core = lhl / "LHL" / "Core.lean"
        lines = core.read_text().splitlines()
        lines.insert(0, "-- a line added upstream")
        core.write_text("\n".join(lines) + "\n")
        code, out = run("--root", str(lhl))
        ok &= check(code == 1 and "mislined: BigStep.while_true_ok header L560, source L561" in out.splitlines(),
                    "line drift is reported mislined")
    # @tg: verifies:: [[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP#Full coverage passes]]
    code, out = run("--proof")
    ok &= check(code == 0 and out.startswith("WpD 17/17, HoareP 15/15"), "proof layer mirror passes")
    with tempfile.TemporaryDirectory() as tmp:
        # @tg: verifies:: [[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP#Missing clause is named]]
        elpi = pathlib.Path(tmp) / "elpi"
        shutil.copytree(ROOT / "elpi", elpi)
        f = elpi / "lh_wp.elpi"
        f.write_text("\n".join(l for l in f.read_text().splitlines()
                               if not l.startswith("% WpD.assume_false — WP/WP.lean:L116")) + "\n")
        code, out = run("--proof", "--elpi", str(elpi))
        ok &= check(code == 1 and "missing: LHL.WP.WpD.assume_false (LHL/WP/WP.lean:116)" in out.splitlines(),
                    "removed proof clause header is named")
    # @tg: verifies:: [[openspec:lh-vcgen#VC clauses mirror vcj#VCGen coverage passes]]
    code, out = run("--vcgen")
    ok &= check(code == 0 and out.startswith("vcj 16/16, rel 15/15, annotAux 15/15"), "VCGen mirror passes")
    with tempfile.TemporaryDirectory() as tmp:
        elpi = pathlib.Path(tmp) / "elpi"
        shutil.copytree(ROOT / "elpi", elpi)
        f = elpi / "lh_vcgen.elpi"
        f.write_text("\n".join(l for l in f.read_text().splitlines()
                               if not l.startswith("% vcj.whileDo — Vcgen/Vcgen.lean:L568")) + "\n")
        code, out = run("--vcgen", "--elpi", str(elpi))
        ok &= check(code == 1 and "missing: LHL.Vcgen.vcj.whileDo (LHL/Vcgen/Vcgen.lean:568)" in out.splitlines(),
                    "removed vcj clause header is named")
    # @tg: verifies:: [[openspec:lh-opsem#Safe rules by BigStep inversion#Opsem coverage passes]]
    code, out = run("--opsem")
    ok &= check(code == 0 and out.startswith("BigStep 39/39 inverted"), "opsem inversion coverage passes")
    with tempfile.TemporaryDirectory() as tmp:
        rules = pathlib.Path(tmp) / "Rules.lean"
        rules.write_text("\n".join(l for l in (ROOT / "LambdaHoare" / "Opsem" / "Rules.lean").read_text().splitlines()
                                   if "-- BigStep.store_oob — " not in l) + "\n")
        code, out = run("--opsem", "--rules", str(rules))
        ok &= check(code == 1 and "missing: BigStep.store_oob (Core.lean:L452)" in out.splitlines(),
                    "a BigStep constructor not inverted is named")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
