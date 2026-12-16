#!/usr/bin/env python3
# @tg: implements:: [[openspec:lh-refute#Benchmark refutations]]
"""Run `lh_refute` on the benchmark tasks LHL marks `not_ok` and write bench/results/M2.json.

Usage: python3 -I bench/refute_tasks.py [--family textbook|svd|all] [--jobs N] [--timeout S]

Each task's theorem is its template's `_not_ok` statement, `¬ LHL.Holds <Spec> <Program>`, checked
with `lake env lean` in a scratch file under .lake/refute/. A task `lh_refute` does not close is
recorded as "not refuted" with the failure report: never as correct. Standard library only.
"""
import argparse
import concurrent.futures
import json
import pathlib
import platform
import re
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL = ROOT / ".lake" / "packages" / "LHL"
WORK = ROOT / ".lake" / "refute"
# lh_refute checks its timeout between candidates; one long ELPI run is cut here.
PROCESS_LIMIT = 300

# Tier-3 witnesses: the `using` tactic a task needs (the same as in tests/RefuteTextbook/).
USING = {
    "kadaneB": """ using
    intro e hb hpost
    simp only [decide_eq_true_eq] at hb
    simp only [KadaneB.spec, KadaneB.IsMaxSlice, KadaneB.Slice, LHL.State.arr, LHL.State.lv,
      LHL.upd, hb] at hpost
    obtain ⟨⟨⟨i, l, hl, hil, hs⟩, _⟩, _⟩ := hpost
    simp at hil hs
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 1 := by omega
    simp at hs""",
}


def manifest_rev(name: str) -> str:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if pkg["name"].strip("«»") == name:
            return pkg["rev"]
    raise SystemExit(f"package {name} not in lake-manifest.json")


def not_ok(family: str) -> list:
    expected = json.loads((LHL / "refs" / family / "expected.json").read_text())
    return sorted(k for k, v in expected.items() if v == "not_ok")


def module(family: str, task: str) -> str:
    return f"LHL.Bench.{'Textbook' if family == 'textbook' else 'Svd'}.{task[0].upper()}{task[1:]}"


def run(family: str, task: str, timeout: int) -> dict:
    mod = module(family, task)
    src = (
        f"import LambdaHoare\nimport {mod}\nset_option maxHeartbeats 4000000\n"
        f"open LHL {mod.rsplit('.', 1)[0]}\n"
        f"theorem {task}_not_ok : ¬ LHL.Holds {mod}.spec {mod}.program := by\n"
        f"  lh_refute (trace := true) (timeout := {timeout}){USING.get(task, '')}\n"
        f"#print axioms {task}_not_ok\n"
    )
    WORK.mkdir(parents=True, exist_ok=True)
    path = WORK / f"{family}_{task}.lean"
    path.write_text(src)
    start = time.monotonic()
    rec = {"family": family, "name": task}
    try:
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                              timeout=PROCESS_LIMIT)
    except subprocess.TimeoutExpired:
        rec.update({"outcome": "not refuted", "wall_ms": PROCESS_LIMIT * 1000,
                    "report": f"process limit: lean did not finish within {PROCESS_LIMIT} s "
                              "(one ELPI run outlasted the search's own timeout)"})
        return rec
    wall_ms = int((time.monotonic() - start) * 1000)
    out = proc.stdout + proc.stderr
    rec["wall_ms"] = wall_ms
    m = re.search(r"lh_refute result: (\{.*\})", out)
    axioms = re.search(r"depends on axioms: \[(.*)\]", out)
    if proc.returncode == 0 and m:
        res = json.loads(m.group(1))
        rec.update({
            "outcome": "refuted",
            "counterexample": {"entry": res["entry"], "oracle": res["oracle"], "result": res["outcome"]},
            "abs": res["abs"], "candidates": res["candidates"], "filtered_pre": res["filtered_pre"],
            "fuel": res["fuel"], "tier": res["tier"], "search_ms": res["search_ms"],
            "kernel_ms": res["kernel_ms"], "heartbeats_k": res["heartbeats_k"],
            "axioms": [a.strip() for a in axioms.group(1).split(",")] if axioms else [],
        })
    else:
        err = re.search(r"error: (lh_refute: .*?)(?=\n\S*\.lean:\d+:\d+: |\n'|\Z)", out, re.S)
        rec.update({"outcome": "not refuted", "report": (err.group(1) if err else out).strip()})
    return rec


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--family", choices=["textbook", "svd", "all"], default="all")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=10)
    args = ap.parse_args()
    families = ["textbook", "svd"] if args.family == "all" else [args.family]
    out = ROOT / "bench" / "results" / "M2.json"
    record = json.loads(out.read_text()) if out.exists() else {"runs": []}
    runs = [r for r in record.get("runs", []) if r["family"] not in families]
    jobs = [(f, t) for f in families for t in not_ok(f)]
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        runs += pool.map(lambda ft: run(ft[0], ft[1], args.timeout), jobs)
    runs.sort(key=lambda r: (r["family"], r["name"]))
    totals = {}
    for fam in ["textbook", "svd"]:
        rs = [r for r in runs if r["family"] == fam]
        if rs:
            done = sum(r["outcome"] == "refuted" for r in rs)
            totals[f"{fam}_not_ok"] = f"{done}/{len(rs)}"
            totals[f"{fam}_tiers"] = {
                str(t): sum(r.get("tier") == t for r in rs) for t in range(4) if any(r.get("tier") == t for r in rs)}
    record = {
        "spike": "M2",
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lhl_rev": manifest_rev("LHL"),
        "lean_elpi_rev": manifest_rev("lean-elpi"),
        "machine": f"{platform.system()} {platform.machine()} {platform.processor()}".strip(),
        "note": "A task not refuted is 'not refuted', never correct. Refutations are kernel-checked "
                "theorems about the program under LHL's semantics.",
        "runs": runs,
        "totals": totals,
    }
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(record, sort_keys=True, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps(totals, sort_keys=True))


if __name__ == "__main__":
    main()
