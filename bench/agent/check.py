#!/usr/bin/env python3
"""The task folder's `./check`: the agent's only way to run Lean.

LHL's arms: grade `Task.lean` with LHL's grader (`Grader.check`) and print its feedback, shaped
by `lhlrun.feedback` as `lhlrun` prints it.  The `lh` arm: run `lh_hoare` on `Cert.lean`, export
the proof with `lh_export`, and grade the region in the hoare arm's template; a failure names
the rule, premise, goal, certificate entry and doc page, and says that the certificate was not
accepted, never that the program is incorrect.

The budget (25 checks) is counted in `.lake/m5/agent/state/<folder>.json`, outside the folder;
the 26th call prints a budget message without running Lean and records stop `checker_budget`.
Output: the feedback text, then one JSON line (`{"verdict": …, "checks_used": …}`).
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys

sys.path.append(str(pathlib.Path(__file__).resolve().parent))  # appended: `queue` must stay the stdlib module
from common import BUDGET, LHL, ROOT  # noqa: E402
import workspace  # noqa: E402

NOT_INCORRECT = ("The certificate was not accepted. This says nothing about the program: it may still be "
                 "correct, with a different certificate.")


def lh_driver(cert_text: str, task_template: str, template_path: pathlib.Path, out: pathlib.Path) -> str:
    """A Lean file: `Cert.lean`, then the hoare task's `_ok` statement proved by `lh_hoare` on
    `LambdaHoare.Agent.cert` and exported."""
    imports = [l for l in cert_text.splitlines() if l.startswith("import ")]
    body = [l for l in cert_text.splitlines() if not l.startswith("import ")]
    stmt = re.search(r"theorem\s+\w+_ok\s*:\s*(.*?)\s*:=\s*by", task_template, re.S)
    if not stmt:
        raise ValueError("Task.lean has no `_ok` theorem")
    using = re.search(r"^-- using:\s*(.+)$", cert_text, re.M)
    cands = " candidates:=LambdaHoare.Agent.candidates" if re.search(r"^def candidates\b", cert_text, re.M) else ""
    tac = f"lh_hoare cert:=LambdaHoare.Agent.cert{cands}" + (f" using {using.group(1).strip()}" if using else "")
    t_imports = [l for l in task_template.splitlines() if l.startswith("import ")]
    return "\n".join(sorted(set(imports + t_imports)) + ["import LambdaHoare", ""] + body + [
        "", "set_option maxHeartbeats 4000000", "open LHL LHL.Bench.Textbook", "",
        f"theorem lh_agent_ok : {stmt.group(1)} := by",
        f'  lh_export arm:=hoare template:="{template_path}" out:="{out}" {tac}', ""])


def run_lean(path: pathlib.Path, timeout_s: int = 600) -> tuple[int, str]:
    try:
        p = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                           timeout=timeout_s)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return -1, f"timeout after {timeout_s} s"


def lh_failure(text: str) -> str:
    """λHoare's structured error, kept whole (rule, premise, goal, entry, doc), plus the notice."""
    i = text.find("error:")
    msg = text[i:] if i >= 0 else text
    return msg[:6000].rstrip() + "\n\n" + NOT_INCORRECT


def default_grader():
    sys.path.insert(0, str(ROOT / "bench"))
    import grader as G  # noqa: PLC0415
    return G.grader()


# @tg: implements:: [[openspec:lh-bench#Check command with a fixed budget]]
def check(ident: str, folder: pathlib.Path, *, grader=None, lean=run_lean) -> tuple[str, dict]:
    """One check of the folder: (feedback text, JSON summary).  Counts against the budget."""
    sp = workspace.state_path(folder)
    state = json.loads(sp.read_text()) if sp.exists() else {"ident": ident, "checks": 0}
    if state["checks"] >= BUDGET:
        state["stop"] = "checker_budget"
        sp.write_text(json.dumps(state))
        return (f"check refused: the budget of {BUDGET} checks is spent",
                {"verdict": None, "checks_used": state["checks"], "stop": "checker_budget"})
    state["checks"] += 1
    sp.parent.mkdir(parents=True, exist_ok=True)
    sp.write_text(json.dumps(state))
    task = workspace.task_of(ident)
    grader = grader or default_grader()
    arm = ident.split("/")[1]
    if arm != "lh":
        res = grader.check(task, (folder / "Task.lean").read_text())
        return res.feedback(), {"verdict": res.verdict, "checks_used": state["checks"]}
    cert = (folder / "Cert.lean").read_text()
    work = ROOT / ".lake" / "m5" / "agent" / "lean"
    work.mkdir(parents=True, exist_ok=True)
    out = work / f"{folder.name}.region.lean"
    if out.exists():
        out.unlink()
    src = work / f"{folder.name}.lean"
    src.write_text(lh_driver(cert, task.template_text(), LHL / task.template, out))
    code, text = lean(src)
    if code != 0 or not out.exists():
        return lh_failure(text), {"verdict": "fail", "reason": "certificate", "checks_used": state["checks"]}
    res = grader.check(task, out.read_text())
    region = out.read_text()
    (folder / "Task.lean").write_text(task.template_text().split("-- !task @start")[0] + "-- !task @start\n" +
                                      region.rstrip("\n") + "\n-- !task @end" +
                                      task.template_text().split("-- !task @end", 1)[1])
    return res.feedback(), {"verdict": res.verdict, "checks_used": state["checks"]}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ident", required=True)
    ap.add_argument("--folder", required=True)
    a = ap.parse_args(argv)
    text, summary = check(a.ident, pathlib.Path(a.folder))
    print(text)
    print(json.dumps(summary))
    return 0 if summary.get("verdict") == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
