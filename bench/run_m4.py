#!/usr/bin/env python3
# @tg: verifies:: [[openspec:lh-opsem#Opsem rule library is small enough to inline#Rule library size recorded]]
"""Measure the VCGen and opsem layers and write bench/results/M4.json.

Usage: python3 -I bench/run_m4.py [--out bench/results/M4.json]

Each theorem of tests/Vcgen.lean and tests/Opsem.lean is checked again in a scratch file under
.lake/m4/, with the profiler and the `lh.proof`/`lh.bench` traces on (heartbeats in thousands, as
`maxHeartbeats` counts them), followed
by `#lh_term_size`. One record per program × method: elaboration, tactic and kernel time,
heartbeats, proof-term size, residual goals and the tactic that closed each, whether `using` was
needed; for VCGen the time of the definitional-equality check of the ELPI conditions against
`LHL.Vcgen.vcj` and the size of the conditions; for opsem the `LambdaHoare.Opsem` rules the term
uses. LHL's own reference proofs (`LHL/Examples/Vcgen.lean`, `LHL/Examples/Proofs.lean`) are measured
the same way, for comparison. `opsem_rules_lines` is the length of LambdaHoare/Opsem/Rules.lean
(at most 600, `lh-opsem#Opsem rule library is small enough to inline`).

Fails (exit 1) when a theorem does not check or the rule library is over 600 lines.
Standard library only. A theorem is about the program under LHL's semantics.
"""
import argparse
import json
import pathlib
import platform
import re
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORK = ROOT / ".lake" / "m4"
TESTS = {"vcgen": ROOT / "tests" / "Vcgen.lean", "opsem": ROOT / "tests" / "Opsem.lean"}
THEOREM = re.compile(r"^theorem (\w+)_(vcgen|opsem)_ok :\s*([\s\S]*?) := by\n((?:  .*\n|    .*\n)+)", re.M)
PROGRAMS = {"svSafe", "arrayMax", "factProg", "clampProg", "searchProg"}
RULES = ROOT / "LambdaHoare" / "Opsem" / "Rules.lean"
# LHL's reference proofs of the same programs: (program, method, the theorems that hold the proof)
REFERENCE = [("arrayMax", "vcgen", ["LHL.Vcgen.Examples.arrayMax_vc"]),
             ("factProg", "vcgen", ["LHL.Vcgen.Examples.fact_vc", "LHL.Vcgen.Examples.factMain_vc"]),
             ("clampProg", "vcgen", ["LHL.Vcgen.Examples.clamp_program_vc"]),
             ("svSafe", "opsem", ["LHL.Examples.svSafe_holds"]),
             ("clampProg", "opsem", ["LHL.Examples.clamp_holds", "LHL.Examples.clampMain_holds"]),
             ("factProg", "opsem", ["LHL.Examples.fact_holds", "LHL.Examples.factMain_holds"])]


def manifest_rev(name: str) -> str:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if pkg["name"].strip("«»") == name:
            return pkg["rev"]
    raise SystemExit(f"package {name} not in lake-manifest.json")


def header(path: pathlib.Path) -> str:
    imports = [l for l in path.read_text().splitlines() if l.startswith("import ")]
    return "\n".join(imports + ["import LambdaHoare.Audit", "import LHL.Examples.Vcgen",
                                "import LHL.Examples.Proofs"]) + (
        "\nset_option profiler true\nset_option profiler.threshold 1\nset_option trace.lh.proof true\n"
        "set_option trace.lh.bench true\nopen LHL LHL.Examples LHL.Vcgen.Examples\n")


def check(name: str, src: str) -> tuple[str, int]:
    WORK.mkdir(parents=True, exist_ok=True)
    path = WORK / f"{name}.lean"
    path.write_text(src)
    start = time.monotonic()
    proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True,
                          timeout=3600)
    return proc.stdout + proc.stderr, int((time.monotonic() - start) * 1000)


def seconds(out: str, what: str) -> float | None:
    ms = [float(v) * (1000 if u == "s" else 1) for v, u in re.findall(rf"{what} took ([\d.]+)(m?s)", out)]
    return round(sum(ms)) if ms else None


def term_size(out: str, thm: str) -> dict:
    m = re.search(rf"term size {re.escape(thm)}: dag (\d+), tree (\d+), rule applications (\d+)", out)
    return dict(zip(("term_dag", "term_tree", "rule_applications"), map(int, m.groups()))) if m else {}


def parse(out: str, thm: str) -> dict:
    rec: dict = term_size(out, thm)
    m = re.search(r"(\d+) residual goals, (\d+) not closed; closed by: (.*)", out)
    if m:
        rec["residual_goals"], rec["not_closed"] = int(m.group(1)), int(m.group(2))
        rec["closed_by"] = {}
        for part in m.group(3).strip().split(", "):
            k, _, v = part.rpartition(" ")
            if v.isdigit():
                rec["closed_by"][k] = int(v)
    bench = re.findall(r"(\w+): defeq (\d+) ms, conditions (\d+) chars, skeleton (\d+) chars", out)
    if bench:
        rec["defeq_ms"] = {p: int(d) for p, d, _, _ in bench}
        rec["conditions_chars"] = {p: int(c) for p, _, c, _ in bench}
        rec["skeleton_chars"] = {p: int(s) for p, _, _, s in bench}
    m = re.search(r"\[lh\.bench\] heartbeats (\d+)", out)
    if m:
        rec["heartbeats"] = int(m.group(1))
    m = re.search(r"opsem rules used: \[(.*?)\]", out)
    if m:
        rec["opsem_rules"] = [r.strip() for r in m.group(1).split(",") if r.strip()]
    rec["tactic_ms"] = seconds(out, r"tactic execution of LambdaHoare\.[\w.]+\.(?:run|evalLh\w+)")
    rec["elaboration_ms"] = seconds(out, "elaboration")
    rec["kernel_ms"] = seconds(out, "type checking")
    rec["checked"] = "error:" not in out
    return rec


def programs() -> list:
    out = []
    for method, path in TESTS.items():
        for prog, meth, stmt, body in THEOREM.findall(path.read_text()):
            if prog not in PROGRAMS:
                continue
            cert = re.search(r"cert:=(\S+)", body)
            out.append({"method": method, "program": prog, "stmt": " ".join(stmt.split()), "body": body,
                        "cert": cert.group(1) if cert else None, "using": " using" in body})
    return out


USED_RULES = '''open Lean in
#eval show CoreM Unit from do
  let some v := (← getEnv).find? `{thm} |>.bind (·.value? (allowOpaque := true)) | throwError "no value"
  let mut seen : Lean.NameSet := {{}}
  let mut todo := v.getUsedConstants.toList
  let mut rules : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    if (`LambdaHoare.Opsem).isPrefixOf c then
      unless c.isInternalDetail do rules := rules.push c
      if let some ci := (← getEnv).find? c then
        if let some w := ci.value? (allowOpaque := true) then todo := w.getUsedConstants.toList ++ todo
    else if c.isInternalDetail then
      if let some ci := (← getEnv).find? c then
        if let some w := ci.value? (allowOpaque := true) then todo := w.getUsedConstants.toList ++ todo
  IO.println s!"opsem rules used: {{(rules.qsort (·.toString < ·.toString)).toList}}"
'''


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(ROOT / "bench" / "results" / "M4.json"))
    args = ap.parse_args()
    runs = []
    for t in programs():
        thm = f"{t['program']}_{t['method']}_ok"
        src = header(TESTS[t["method"]]) + \
            f"theorem {thm} : {t['stmt']} := by\n{t['body']}" + \
            f"set_option maxHeartbeats 0 in\n#lh_term_size {thm}\n"
        if t["method"] == "opsem":
            src += USED_RULES.format(thm=thm)
        out, wall = check(thm, src)
        rec = {"name": thm, "program": t["program"], "method": t["method"], "using": t["using"],
               "wall_ms": wall, **parse(out, thm)}
        runs.append(rec)
        print(f"{thm}: {rec.get('residual_goals')} residuals, defeq {rec.get('defeq_ms')}, "
              f"dag {rec.get('term_dag')}, {wall} ms, checked {rec['checked']}")
    reference = []
    for prog, method, thms in REFERENCE:
        src = header(TESTS[method]) + "".join(f"set_option maxHeartbeats 0 in\n#lh_term_size {thm}\n" for thm in thms)
        out, wall = check(f"ref_{prog}_{method}", src)
        sizes = [term_size(out, thm) for thm in thms]
        rec = {"theorems": thms, "program": prog, "method": method,
               **{k: sum(s.get(k, 0) for s in sizes) for k in ("term_dag", "term_tree")}}
        reference.append(rec)
        print(f"{prog} {method} reference: dag {rec.get('term_dag')}")
    lines = len(RULES.read_text().splitlines())
    record = {
        "lean_elpi_rev": manifest_rev("lean-elpi"),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lhl_rev": manifest_rev("LHL"),
        "machine": f"{platform.system()} {platform.machine()} {platform.processor()}".strip(),
        "note": "Theorems hold of the programs under LHL's semantics. VCGen: the ELPI conditions are "
                "checked against LHL.Vcgen.vcj by definitional equality before any proof is built "
                "(defeq_ms per body). Opsem: SafeD terms from M3's WP clauses, sound by induction on "
                "LHL.BigStep (safe_of). reference: LHL's own proofs of the same programs.",
        "opsem_rules_lines": lines,
        "reference": reference,
        "runs": runs,
        "totals": {"theorems": len(runs), "checked": sum(r["checked"] for r in runs),
                   "using": sum(r["using"] for r in runs)},
    }
    pathlib.Path(args.out).write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    bad = [r["name"] for r in runs if not r["checked"]]
    if lines > 600:
        bad.append(f"LambdaHoare/Opsem/Rules.lean has {lines} lines (> 600)")
    if bad:
        print("FAIL: " + ", ".join(bad))
        return 1
    print(f"opsem_rules_lines {lines}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
