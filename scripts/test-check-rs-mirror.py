#!/usr/bin/env python3
"""Scenario tests of scripts/check-rs-mirror.py and of the committed LLBC export.

  python3 -I scripts/test-check-rs-mirror.py           (exit 0 when every scenario holds)
  python3 -I scripts/test-check-rs-mirror.py --export  also re-export the signature and diff (needs lake)
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
SIG = ROOT / "rust" / "elpi" / "lh_rs_sig.elpi"


def run(script, *args):
    r = subprocess.run([sys.executable, "-I", str(ROOT / "scripts" / script), *args], capture_output=True, text=True)
    return r.returncode, r.stdout


def check(cond, what):
    print(("ok   " if cond else "FAIL ") + what)
    return cond


# The files `eval_rvalue_total` rests on, up to the layer that proves arithmetic total.
TOTALITY = ["Llbc", "ExecFn", "Statement", "Total/Arith", "Total/Ops"]


def totality_without(rule):
    """Delete `rule` from copies of the signature and the export, regenerate the interpreter, and
    recheck the totality proofs on the copies. Returns the first file that fails and the theorem that breaks, or (None, "")."""
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        src, out = root / "rust" / "LambdaHoareRust", root / "out"
        shutil.copytree(ROOT / "rust" / "LambdaHoareRust", src)
        (root / "rust" / "elpi").mkdir()
        (root / "scripts").mkdir()
        shutil.copy(ROOT / "scripts" / "gen-exec-facts.py", root / "scripts")
        if rule:
            sig, n = re.subn(rf"^{rule} : .*\n", "", SIG.read_text(), flags=re.M)
            exp, m = re.subn(rf"^  \| {rule} .*\n", "", (src / "Llbc.lean").read_text(), flags=re.M)
            if (n, m) != (1, 1):
                return "Llbc", f"{rule}: {n} clauses and {m} constructors deleted, expected one of each"
            (src / "Llbc.lean").write_text(exp)
        else:
            sig = SIG.read_text()
        (root / "rust" / "elpi" / SIG.name).write_text(sig)
        subprocess.run([sys.executable, "-I", str(root / "scripts" / "gen-exec-facts.py")], check=True,
                       capture_output=True)
        path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT / "rust", check=True,
                              capture_output=True, text=True).stdout.strip()
        for f in TOTALITY:
            olean = out / "LambdaHoareRust" / f"{f}.olean"
            olean.parent.mkdir(parents=True, exist_ok=True)
            # `lean` itself, not `lake env lean`: the copies' .olean files must come first on the path
            r = subprocess.run(["lean", "-R", str(root / "rust"), "-o", str(olean), str(src / f"{f}.lean")],
                               cwd=ROOT / "rust", capture_output=True, text=True,
                               env={**os.environ, "LEAN_PATH": f"{out}:{path}"})
            if r.returncode != 0:
                # name the theorem of the first error
                m = re.search(rf"{re.escape(f)}\.lean:(\d+):", r.stdout)
                above = (src / f"{f}.lean").read_text().split("\n")[:int(m[1])] if m else []
                broken = [ln.split()[1] for ln in above if ln.startswith("theorem ")]
                return f, broken[-1] if broken else r.stdout + r.stderr
    return None, ""


def main() -> int:
    ok = True
    # @tg: verifies:: [[openspec:rs-semantics#LLBC LF signature#Mirror check passes on the pinned Charon]]
    code, out = run("check-rs-mirror.py")
    ok &= check(code == 0, "the mirror check passes on the committed signature")
    for c, rule in (("StatementKind::Assign", "exec_assign"), ("Operand::Move", "eval_move"),
                    ("Rvalue::Ref", "eval_ref_mut"), ("ProjectionElem::Index", "locate_index")):
        ok &= check(re.search(rf"^{re.escape(c)} \(.*\): .*\b{rule}\b", out, re.M) is not None,
                    f"it prints {c} with {rule}")
    # @tg: verifies:: [[openspec:rs-semantics#LLBC LF signature#A constructor without a rule is reported]]
    with tempfile.TemporaryDirectory() as d:
        sig = pathlib.Path(d) / "sig.elpi"
        sig.write_text("\n".join(ln for ln in SIG.read_text().split("\n") if not ln.startswith("exec_loop_continue :")))
        code, out = run("check-rs-mirror.py", "--sig", str(sig))
        ok &= check(code == 1, "deleting exec_loop_continue fails the check")
        ok &= check("ERROR StatementKind::Continue" in out, "and names StatementKind::Continue as uncovered")
    # @tg: verifies:: [[openspec:rs-proof#WP rules over LLBC#One rule per statement form]]
    code, out = run("check-rs-mirror.py", "--proof")
    ok &= check(code == 0, "the proof mirror check passes on the committed rules and planner")
    for f, rule in (("s_assign", "Wp.assign"), ("s_loop", "Wp.loop"), ("s_call", "Wp.call, Wp.call_rel"),
                    ("s_panic", "no rule, faults"), ("s_ub", "no rule, faults")):
        ok &= check(re.search(rf"^{f}: {re.escape(rule)}", out, re.M) is not None, f"it prints {f} with {rule}")
    wp = ROOT / "rust" / "LambdaHoareRust" / "Proof" / "Wp.lean"
    planner = ROOT / "rust" / "elpi" / "lh_rs_proof.elpi"
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Wp.lean"
        src = wp.read_text()
        f.write_text(src.replace("  | brk {Q S N} : Good Q (.o_break N S) → Wp F Γ (.s_break N) Q S\n", ""))
        ok &= check(f.read_text() != src, "Wp.brk can be deleted from a copy")
        code, out = run("check-rs-mirror.py", "--proof", "--wp", str(f))
        ok &= check(code == 1 and "ERROR s_break: a statement form with no Wp rule" in out,
                    "deleting Wp.brk fails the check, naming s_break")
        # @tg: verifies:: [[openspec:rs-proof#Proof plans built in ELPI#Clause coverage]]
        f = pathlib.Path(d) / "planner.elpi"
        lines = planner.read_text().split("\n")
        i = next(i for i, ln in enumerate(lines) if ln.startswith("% Wp.loop — "))
        f.write_text("\n".join(lines[:i] + lines[i + 2:]))
        code, out = run("check-rs-mirror.py", "--proof", "--planner", str(f))
        ok &= check(code == 1 and re.search(r"^ERROR Wp\.loop .*no clause in lh_rs_proof", out, re.M) is not None,
                    "deleting the planner's loop clause fails the check, naming Wp.loop")
    # @tg: verifies:: [[openspec:rs-semantics#Statement file#Statement file is small and self-contained]]
    stmt = (ROOT / "rust" / "LambdaHoareRust" / "Statement.lean").read_text()
    ok &= check(stmt.count("\n") <= 220, f"Statement.lean has {stmt.count(chr(10))} lines (at most 220)")
    imports = re.findall(r"^import (\S+)", stmt, re.M)
    ok &= check(imports == ["LambdaHoareRust.Llbc"], f"Statement.lean imports only LambdaHoareRust.Llbc ({imports})")
    if "--export" in sys.argv:
        r = subprocess.run(["lake", "env", "lean", "LambdaHoareRust/Statement.lean"], cwd=ROOT / "rust",
                           capture_output=True, text=True)
        ok &= check(r.returncode == 0, "lake env lean rust/LambdaHoareRust/Statement.lean succeeds")
        # @tg: verifies:: [[openspec:rs-semantics#Exported Lean semantics#Committed export is up to date]]
        code, out = run("export-llbc.py", "--check")
        ok &= check(code == 0, "the committed export equals a fresh export")
        # @tg: verifies:: [[openspec:rs-semantics#Totality of expression judgments#Missing fault rule breaks totality]]
        f, err = totality_without(None)
        ok &= check(f is None, "the totality proofs behind eval_rvalue_total check on unchanged copies")
        f, err = totality_without("binop_div_zero")
        ok &= check((f, err) == ("Total/Ops", "Arith?_sat"),
                    f"without binop_div_zero, eval_rvalue_total has no proof (first failure: {err} in {f})")
        code, out = run("gen-rs-images.py", "--check")
        ok &= check(code == 0, "the generated test images are up to date")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
