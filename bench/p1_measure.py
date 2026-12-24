#!/usr/bin/env python3
# @tg: implements:: [[openspec:paper-p1#Results come only from result files]]
"""Write bench/results/P1.json: the measurements paper P1 needs beyond M2, M3 and M5.

Usage: python3 -I bench/p1_measure.py [--chain 2..6] [--jobs 4] [--reuse-chain] [--reuse-goals]

- arms, failures, size: derived from bench/results/M5-nollm.json, the certificates and LHL's
  VCGen references. The failure causes come from the export messages the M5 run kept in
  .lake/m5/results/hoare/, checked against the committed attempts.
- side goals: each exported Hoare script that LHL's grader passed is elaborated again with its
  closing tactic replaced by one that prints the open goals' tags.
- chain: `lh_hoare` on LHL's `chain n`: kernel-term size, printed derivation and time.
- refute: medians over the 23 negative Textbook tasks of M2.json.

Standard library only. Theorems are about the programs under LHL's semantics.
"""
import argparse
import collections
import concurrent.futures as cf
import json
import math
import pathlib
import re
import statistics
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "bench"))
from run_m3 import parse  # noqa: E402

LHL = ROOT / ".lake" / "packages" / "LHL"
RESULTS = ROOT / "bench" / "results"
WORK = ROOT / ".lake" / "p1"
CLOSER = re.compile(r"^    set_option linter\.unusedSimpArgs false in all_goals first.*\n", re.M)
PRINT_TAGS = """    run_tac do
      for g in (← Lean.Elab.Tactic.getUnsolvedGoals) do IO.println s!"GOAL|{← g.getTag}"
    all_goals sorry
"""


def code_lines(text: str) -> int:
    """Lines that are neither blank nor comment."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return sum(1 for l in text.splitlines() if l.strip() and not l.strip().startswith("--"))


def lean(path: pathlib.Path, timeout: int) -> str:
    p = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                       timeout=timeout)
    return p.stdout + p.stderr


def script_of(region: str) -> str:
    """The theorem and its proof, without the fixed helper tactics every export starts with."""
    return region[re.search(r"^theorem ", region, re.M).start():]


def arms(m5: dict) -> dict:
    out = {}
    for arm, tasks in m5["arms"].items():
        won = [t for t in tasks.values() if t["solved"]]
        out[arm] = {"solved": len(won), "attempted": len(tasks),
                    "solved_extracted": sum(t["certificate_source"] == "vcgen" for t in won),
                    "solved_hand": sum(t["certificate_source"] == "hand" for t in won)}
    return out


def failures(m5: dict) -> dict:
    attempts = [json.loads(l) for l in (RESULTS / "M5-nollm" / "attempts.jsonl").read_text().splitlines()]
    rule = {a["task"]: a["export"]["rule"] for a in attempts if a["arm"] == "hoare"}
    causes, premises, cuts = collections.Counter(), collections.Counter(), 0
    extracted = collections.Counter()
    tasks = {}
    for bench, t in m5["arms"]["lh"].items():
        if t["solved"]:
            continue
        ex = json.loads((ROOT / ".lake/m5/results/hoare" / f"{bench}.json").read_text())["export"]
        if ex.get("rule") != rule[bench]:
            raise SystemExit(f"{bench}: the cached export is not the committed run")
        if t["certificate_source"] == "none":
            cause = "no_certificate"
        elif "maximum number of heartbeats" in ex["error"]:
            cause = "heartbeats"
        elif re.search(r"lh_hoare: failed\s+rule:.*?\s+goal:", ex["error"], re.S):
            cause = "closer"
            premises[t["rule"].split("premise ")[1]] += 1
        else:
            raise SystemExit(f"{bench}: unclassified failure: {ex['error'][:300]}")
        causes[cause] += 1
        cuts += bool(t["cuts_dropped"])
        if t["certificate_source"] == "vcgen":
            extracted[cause] += 1
        tasks[bench] = cause
    loops = {k: premises.pop(k) for k in ("body", "exit")}
    return {"causes": dict(causes), "total": sum(causes.values()),
            "unplanned": causes["heartbeats"] + causes["no_certificate"],
            "open_premise": {**loops, "outside": sum(premises.values())}, "with_dropped_cut": cuts,
            "extracted": dict(extracted), "tasks": tasks}


def sizes(m5: dict) -> dict:
    rows = {}
    for bench, t in m5["arms"]["lh"].items():
        ref = LHL / "refs" / "textbook" / "vcgen" / f"{bench}.lean"
        if t["certificate_source"] != "vcgen" or not ref.exists():
            continue
        cert = (ROOT / "certs" / "textbook" / f"{bench}.lean").read_text()
        cert = re.sub(r"^(namespace|end|import|open) .*$", "", cert, flags=re.M)
        reference = re.sub(r"^open .*$", "", ref.read_text(), flags=re.M)
        c, r = code_lines(cert), code_lines(reference)
        kept = lambda t: sum(1 for l in re.sub(r"/-!.*?-/", "", t, flags=re.S).splitlines() if l.strip())  # noqa: E731
        rows[bench] = {"certificate_lines": c, "reference_lines": r, "ratio": round(c / r, 3),
                       "solved": t["solved"], "loops": t["invariants"],
                       "ratio_with_comments": kept(cert) / kept(reference),
                       "ratio_chars": t["certificate_chars"] / t["reference"]["chars"],
                       "ratio_to_tsv": c / t["reference"]["lines"]}
    med = lambda xs: round(statistics.median(xs), 2)  # noqa: E731
    scripts = {b: script_of((ROOT / ".lake/m5/regions/hoare" / f"{b}.lean").read_text())
               for b, t in m5["arms"]["lh"].items() if t["solved"]}
    return {"paired_tasks": len(rows), "median_ratio": med([r["ratio"] for r in rows.values()]),
            # the same median under other ways of counting; `to_tsv` mixes two: our certificate count
            # over the line count of LHL's RESULTS.tsv, which keeps comments
            **{f"median_{k}": med([r[k] for r in rows.values()])
               for k in ("ratio_with_comments", "ratio_chars", "ratio_to_tsv")},
            "min_ratio": min(r["ratio"] for r in rows.values()),
            "max_ratio": max(r["ratio"] for r in rows.values()),
            "at_most_quarter": sum(r["ratio"] <= 0.25 for r in rows.values()),
            "median_ratio_solved": med([r["ratio"] for r in rows.values() if r["solved"]]),
            "median_ratio_loops": med([r["ratio"] for r in rows.values() if r["loops"]]),
            "script_lines_median": statistics.median([code_lines(s) for s in scripts.values()]),
            "script_chars_median": statistics.median([len(s) for s in scripts.values()]),
            "tasks": rows}


def goal_tags(bench: str) -> list[str]:
    region = (ROOT / ".lake/m5/regions/hoare" / f"{bench}.lean").read_text()
    template = (LHL / "tasks/textbook/hoare" / f"{bench}.lean").read_text()
    pre, rest = template.split("-- !task @start", 1)
    region, n = CLOSER.subn(lambda _: PRINT_TAGS, region)
    if n != 1:
        raise SystemExit(f"{bench}: {n} closing tactics in the exported script")
    path = WORK / f"goals_{bench}.lean"
    path.write_text(pre + region + rest.split("-- !task @end", 1)[1])
    out = lean(path, 600)
    if ": error" in out:
        raise SystemExit(f"{bench}: {out[:600]}")
    return re.findall(r"^GOAL\|(.*)$", out, re.M)


def side_goals(m5: dict, jobs: int) -> dict:
    benches = [b for b, t in m5["arms"]["lh"].items() if t["solved"]]
    with cf.ThreadPoolExecutor(jobs) as pool:
        tags = dict(zip(benches, pool.map(goal_tags, benches)))
    kinds = collections.Counter()
    for ts in tags.values():
        for t in ts:
            m = re.search(r"_while\d+_(def|body|exit)_", t)
            kinds[{"def": "guard", "body": "body", "exit": "exit"}[m.group(1)] if m else "outside"] += 1
    return {"kinds": {k: kinds[k] for k in ("guard", "body", "exit", "outside")},
            "total": sum(kinds.values()), "tasks": tags}


def chain_one(n: int) -> dict:
    """`chain n` by `lh_hoare`. `term_chars` is the printed derivation, the one part of an exported
    script that grows with n. The whole export is not measured: `lh_export` refuses these programs,
    because its script does not re-elaborate (the `change` step fails on `chain n`)."""
    thm = f"chain{n}_hoare"
    path = WORK / f"chain{n}.lean"
    path.write_text("import LambdaHoare\nimport LambdaHoare.Audit\nimport LHL.Examples.Vcgen\n"
                    "set_option profiler true\nset_option profiler.threshold 1\nset_option trace.lh.proof true\n"
                    "set_option lh.print_term true\n"
                    "set_option maxHeartbeats 0\nopen LHL LHL.Examples LHL.Vcgen.Examples\n"
                    f"theorem {thm} : LHL.Hoare.ProgramProvable safetySpec (chain {n}) := by\n  lh_hoare\n"
                    f"#lh_term_size {thm}\n")
    t0 = time.monotonic()
    text = lean(path, 3600)
    rec = parse(text, thm)
    printed = re.search(r"term for main:\n(.*?)\n(?=\[|\S+ took|/|\w[^\n]* took|term size)", text, re.S)
    if not rec["checked"] or not printed:
        raise SystemExit(f"chain {n}: {text[:1500]}")
    keep = ("term_dag", "term_tree", "rule_applications", "residual_goals", "kernel_ms", "tactic_ms")
    return {**{k: rec[k] for k in keep}, "term_chars": len(printed.group(1)),
            "inferred": rec["inferred_total"], "wall_s": round(time.monotonic() - t0, 1)}


def fit(xs: list[int], ys: list[float]) -> dict:
    """R² of a linear and of an exponential least-squares fit, both on the original scale."""
    def ols(x, y):
        mx, my = statistics.mean(x), statistics.mean(y)
        b = sum((p - mx) * (q - my) for p, q in zip(x, y)) / sum((p - mx) ** 2 for p in x)
        return my - b * mx, b
    def r2(pred):
        m = statistics.mean(ys)
        return round(1 - sum((y - p) ** 2 for y, p in zip(ys, pred)) / sum((y - m) ** 2 for y in ys), 4)
    a, b = ols(xs, ys)
    la, lb = ols(xs, [math.log(y) for y in ys])
    lin, exp = r2([a + b * x for x in xs]), r2([math.exp(la + lb * x) for x in xs])
    return {"linear_r2": lin, "exponential_r2": exp, "growth_per_step": round(math.exp(lb), 2),
            "last_step": round(ys[-1] / ys[-2], 2), "best": "linear" if lin >= exp else "exponential"}


def chain(lo: int, hi: int, jobs: int) -> dict:
    ns = list(range(lo, hi + 1))
    with cf.ThreadPoolExecutor(jobs) as pool:
        rows = dict(zip(ns, pool.map(chain_one, ns)))
    return {"rows": {str(n): r for n, r in rows.items()}}


def fits(rows: dict) -> dict:
    ns = sorted(map(int, rows))
    return {k: fit(ns, [rows[str(n)][k] for n in ns]) for k in ("term_dag", "term_chars", "inferred")}


def refute() -> dict:
    tasks = [t for t in json.loads((RESULTS / "M2.json").read_text())["tasks"].values()
             if t["family"] == "textbook"]
    won = [t for t in tasks if t["status"] == "refuted"]
    med = lambda k: statistics.median(t[k] for t in won)  # noqa: E731
    return {"refuted": len(won), "tasks": len(tasks), "witness_size_median": med("total_abs"),
            "witness_size_max": max(t["total_abs"] for t in won), "fuel_median": med("fuel"),
            "search_ms_median": med("search_ms"), "after_search_ms_median": med("kernel_ms")}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--chain", default="2..6")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--reuse-chain", action="store_true", help="keep the chain rows of P1.json")
    ap.add_argument("--reuse-goals", action="store_true", help="keep the side goals of P1.json")
    args = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    path = RESULTS / "P1.json"
    old = json.loads(path.read_text()) if path.exists() else {}
    m5 = json.loads((RESULTS / "M5-nollm.json").read_text())
    lo, hi = map(int, args.chain.split(".."))
    ch = old["chain"] if args.reuse_chain else chain(lo, hi, args.jobs)
    ch["fit"] = fits(ch["rows"])
    lh = [t for t in m5["arms"]["lh"].values() if t["solved"]]
    doc = {"schema": "lh-p1/1", "positive": m5["denominator"], "arms": arms(m5), "failures": failures(m5),
           "size": sizes(m5), "side_goals": old["side_goals"] if args.reuse_goals else side_goals(m5, args.jobs),
           "hand_certificates": sum(t["certificate_source"] == "hand" for t in m5["arms"]["lh"].values()),
           "unification": {"benches": len(json.loads((RESULTS / "M5-unif.json").read_text())["benches"])},
           "chain": ch, "refute": refute(),
           "heartbeats_median": statistics.median(t["heartbeats"]["total"] for t in lh),
           "note": "Unsolved means the certificate and the fixed closer gave no proof LHL's grader accepts; "
                   "it says nothing about the program. chain n is proved with lh_hoare, without cuts."}
    path.write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    brief = {k: ({a: b for a, b in v.items() if a not in ("tasks",)} if isinstance(v, dict) else v)
             for k, v in doc.items()}
    print(json.dumps(brief, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
