#!/usr/bin/env python3
# @tg: implements:: [[openspec:lh-refute#Benchmark refutations]]
"""Run `lh_refute` on the benchmark tasks marked not_ok and write bench/results/M2.json.

Usage: python3 -I bench/refute_tasks.py [--family textbook|svd|all] [--jobs N]

For each task it writes a one-theorem Lean file to a temporary directory, stated exactly as the
task template's `_not_ok` theorem (`tasks/<family>/statements.jsonl`), checks it with
`lake env lean` and reads back the messages: the `#measure` line (wall time, heartbeats), the
search time, the printed term (`lh_refute?`: fuel, oracle, entry state) and the witness tier.
Textbook tasks are the M2 target (23/23); SVD tasks are measured, not required. A task not
refuted is "not refuted", never "correct": its failure report is kept in the results.
Standard library only; keys are sorted.
"""
import argparse
import concurrent.futures
import json
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL = ROOT / ".lake" / "packages" / "LHL"
RESULTS = ROOT / "bench" / "results" / "M2.json"
TIMEOUT_S = 600

# Tier-3 tasks: the postcondition witness needs a proof the search cannot build. The same
# tactics are in tests/RefuteTextbook/*.lean.
USING = {
    "kadaneB": """
    intro e hb hpost
    simp only [decide_eq_true_eq] at hb
    obtain ⟨⟨⟨i, l, hl, hil, hs⟩, -⟩, -⟩ := hpost
    simp [LHL.State.lv, LHL.State.arr, LHL.upd, hb.2] at hil hs
    have hi : i = 0 := by omega
    have hl1 : l = 1 := by omega
    subst hi hl1; simp at hs""",
}


def not_ok_tasks(family: str) -> list[str]:
    expected = json.loads((LHL / "refs" / family / "expected.json").read_text())
    return sorted(k for k, v in expected.items() if v == "not_ok")


def statements(family: str) -> dict[str, str]:
    """Task name → the type of its `_not_ok` theorem (from the opsem templates)."""
    out = {}
    for line in (LHL / "tasks" / family / "statements.jsonl").read_text().splitlines():
        rec = json.loads(line)
        _, kind, name = rec["id"].split("/")
        if kind != "opsem":
            continue
        for thm in rec["offered"]:
            if thm["name"].endswith("_not_ok"):
                out[name] = thm["type"]
    return out


def lean_file(name: str, stmt: str) -> str:
    module = re.search(r"(LHL\.Bench\.\w+\.\w+)\.spec", stmt).group(1)
    tac = "lh_refute? (trace := true)"
    if name in USING:
        tac += " using" + USING[name]
    return (
        "import Common.Measure\nimport LambdaHoare\n"
        f"import {module}\n\n"
        "set_option Elab.async false\nset_option maxHeartbeats 0\nset_option lh_refute.timing true\n\n"
        f'#measure "{name}" in\ntheorem {name}_not_ok : {stmt} := by\n  {tac}\n'
    )


def parse(name: str, out: str, wall_s: float) -> dict:
    rec: dict = {"task": name}
    m = re.search(r"MEASURE (\{.*\})", out)
    meas = json.loads(m.group(1)) if m else {}
    rec["wall_ms"] = meas.get("wall_ms")
    rec["heartbeats"] = meas.get("heartbeats")
    rec["process_s"] = round(wall_s, 2)
    t = re.search(r"lh_refute timing: search (\d+) ms, candidates (\d+)", out)
    if t:
        rec["search_ms"] = int(t.group(1))
        rec["candidates"] = int(t.group(2))
        if rec["wall_ms"] is not None:
            rec["kernel_ms"] = max(0, rec["wall_ms"] - rec["search_ms"])
    term = re.search(r"^LHL\.Interp\.not_holds_of_runRefutes \(n := (\d+)\) \(hs := (\[[^\]]*\])\) "
                     r"\(σ₀ := \((.*?)\)\) \(bad", out, re.M)
    tier = re.search(r"lh_refute: witness tier (\d)", out)
    refuted = bool(meas.get("ok")) and term is not None and tier is not None
    rec["status"] = "refuted" if refuted else "not refuted"
    if refuted:
        rec["fuel"] = int(term.group(1))
        rec["oracle"] = json.loads(term.group(2))
        rec["entry"] = term.group(3)
        rec["tier"] = int(tier.group(1))
        # total absolute value of the inputs: the numbers of σ₀ outside its quoted names
        values = re.sub(r'"[^"]*"', "", term.group(3))
        nums = [int(x) for x in re.findall(r"-?\d+", values)] + rec["oracle"]
        rec["total_abs"] = sum(abs(x) for x in nums)
    else:
        errs = re.findall(r"error: (lh_refute: .*?)(?=\n\S|\Z)", out, re.S)
        rec["failure"] = errs[0].strip() if errs else out.strip()[-2000:]
    return rec


def run_task(family: str, name: str, stmt: str, tmp: pathlib.Path) -> dict:
    f = tmp / f"{family}_{name}.lean"
    f.write_text(lean_file(name, stmt))
    t0 = time.monotonic()
    try:
        p = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True,
                           text=True, timeout=TIMEOUT_S)
        out = p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        out = f"error: lh_refute: the Lean process exceeded {TIMEOUT_S} s"
    rec = parse(name, out, time.monotonic() - t0)
    rec["family"] = family
    return rec


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--family", choices=["textbook", "svd", "all"], default="all")
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    families = ["textbook", "svd"] if args.family == "all" else [args.family]
    old = json.loads(RESULTS.read_text()) if RESULTS.exists() else {}
    results = dict(old.get("tasks", {}))
    # build the task modules first (LHL's benchmark modules are not built by default)
    mods = sorted({re.search(r"(LHL\.Bench\.\w+\.\w+)\.spec", st).group(1)
                   for fam in families for st in statements(fam).values()
                   if fam})
    wanted = {re.search(r"(LHL\.Bench\.\w+\.\w+)\.spec", statements(fam)[n]).group(1)
              for fam in families for n in not_ok_tasks(fam)}
    subprocess.run(["lake", "build", "Spikes", "LambdaHoare"] + [m for m in mods if m in wanted],
                   cwd=ROOT, check=True, capture_output=True)
    with tempfile.TemporaryDirectory() as d, concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        tmp = pathlib.Path(d)
        futs = []
        for fam in families:
            stmts = statements(fam)
            for name in not_ok_tasks(fam):
                futs.append(ex.submit(run_task, fam, name, stmts[name], tmp))
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            results[f"{rec['family']}/{rec['task']}"] = rec
            print(f"{rec['family']}/{rec['task']}: {rec['status']}", flush=True)
    totals = {}
    for fam in ["textbook", "svd"]:
        recs = [r for k, r in results.items() if k.startswith(fam + "/")]
        if recs:
            n = sum(r["status"] == "refuted" for r in recs)
            totals[f"{fam}_not_ok"] = f"{n}/{len(not_ok_tasks(fam))}"
            tiers: dict[str, int] = {}
            for r in recs:
                if r["status"] == "refuted":
                    tiers[str(r["tier"])] = tiers.get(str(r["tier"]), 0) + 1
            totals[f"{fam}_tiers"] = tiers
    out = {
        "change": "m2-refutations",
        "note": "A task not refuted is 'not refuted', not correct. Refutations are about the "
                "program under LHL's semantics (LHL @1cd8c69).",
        "tasks": results,
        "totals": totals,
    }
    RESULTS.write_text(json.dumps(out, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    print(json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
