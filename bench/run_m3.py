#!/usr/bin/env python3
# @tg: implements:: [[openspec:lh-certificates#Certificates hold only invariants and contracts]]
"""Measure the proof layer and write bench/results/M3.json.

Usage: python3 -I bench/run_m3.py [--chain 3..7] [--out bench/results/M3.json]

Each theorem of tests/WP.lean and tests/Hoare.lean is checked again in a scratch file under
.lake/m3/, with the profiler and the `lh.proof` trace on, followed by `#lh_term_size` and, when it
has a certificate, `#lh_cert_audit`. One record per program × method: elaboration and tactic time,
proof-term size (as a DAG, as a tree, and its `WpD`/`HoareP` rule applications), residual goals and
the tactic that closed each, inferred assertions (`seq`, conditional, leaf), certificate entries
(invariants, contracts, cuts, intermediate assertions) and whether `using` was needed.

`chain n` (LHL/Examples/Vcgen.lean:262, no cuts) is measured for n in the --chain range: the
inferred assertions and the rule applications grow linearly in n; the residual goals (one per path
through the conditionals) and the full term grow as 2^(n+1), as LHL's own `vc_intros` paths do.

Fails (exit 1) when a certificate holds an intermediate assertion or a theorem does not check.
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
WORK = ROOT / ".lake" / "m3"
TESTS = {"wp": ROOT / "tests" / "WP.lean", "hoare": ROOT / "tests" / "Hoare.lean"}
THEOREM = re.compile(r"^theorem (\w+)_(wp|hoare)_ok : (.*?) := by\n((?:  .*\n|    .*\n)+)", re.M)
PROGRAMS = {"svSafe", "arrayMax", "factProg", "clampProg", "searchProg"}


def manifest_rev(name: str) -> str:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if pkg["name"].strip("«»") == name:
            return pkg["rev"]
    raise SystemExit(f"package {name} not in lake-manifest.json")


def header(path: pathlib.Path) -> str:
    imports = [l for l in path.read_text().splitlines() if l.startswith("import ")]
    return "\n".join(imports + ["import LambdaHoare.Audit", "import LHL.Examples.Vcgen"]) + (
        "\nset_option profiler true\nset_option profiler.threshold 1\nset_option trace.lh.proof true\n"
        "open LHL LHL.Examples LHL.Vcgen.Examples\n")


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


def parse(out: str, thm: str) -> dict:
    rec: dict = {}
    m = re.search(rf"term size {thm}: dag (\d+), tree (\d+), rule applications (\d+)", out)
    if m:
        rec["term_dag"], rec["term_tree"], rec["rule_applications"] = map(int, m.groups())
    inf = re.findall(r"(\w+): inferred (\d+) \S+ — \S+ assertions, (\d+) conditional and (\d+) leaf "
                     r"preconditions; (\d+) obligations", out)
    rec["inferred"] = {p: {"seq": int(s), "conditional": int(c), "leaf": int(l), "obligations": int(o)}
                       for p, s, c, l, o in inf}
    m = re.search(r"(\d+) residual goals, (\d+) not closed; closed by: (.*)", out)
    if m:
        rec["residual_goals"], rec["not_closed"] = int(m.group(1)), int(m.group(2))
        rec["closed_by"] = {k: int(v) for k, v in re.findall(r"([\w ]+?) (\d+)(?:, |$)", m.group(3))}
    rec["tactic_ms"] = seconds(out, r"tactic execution of LambdaHoare\.\w+\.lh\w+")
    rec["elaboration_ms"] = seconds(out, "elaboration")
    rec["kernel_ms"] = seconds(out, "type checking")
    audit = re.findall(r"^(\w+): loops (\d+), invariants (\d+), cuts (\d+), contract (\w+)", out, re.M)
    if audit:
        rec["certificate"] = {p: {"loops": int(l), "invariants": int(i), "cuts": int(c), "contract": k}
                              for p, l, i, c, k in audit}
    m = re.search(r"intermediate assertions in the certificate: (\d+)", out)
    rec["intermediate_in_cert"] = int(m.group(1)) if m else 0
    cert = rec.get("certificate", {})
    rec["loops"] = sum(c["loops"] for c in cert.values())
    rec["invariants"] = sum(c["invariants"] for c in cert.values())
    rec["cuts_given"] = sum(c["cuts"] for c in cert.values())
    rec["inferred_total"] = sum(v["seq"] + v["conditional"] + v["leaf"] for v in rec["inferred"].values())
    rec["checked"] = "error:" not in out
    return rec


def programs() -> list:
    out = []
    for method, path in TESTS.items():
        for prog, meth, stmt, body in THEOREM.findall(path.read_text()):
            if prog not in PROGRAMS:
                continue
            cert = re.search(r"cert:=(\S+)", body)
            out.append({"method": method, "program": prog, "stmt": stmt, "body": body,
                        "cert": cert.group(1) if cert else None, "using": " using" in body})
    return out


# @tg: verifies:: [[openspec:lh-certificates#Certificates hold only invariants and contracts#Measured on the four M3 programs]]
def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--chain", default="3..7")
    ap.add_argument("--out", default=str(ROOT / "bench" / "results" / "M3.json"))
    args = ap.parse_args()
    lo, hi = map(int, args.chain.split(".."))
    runs = []
    for t in programs():
        thm = f"{t['program']}_{t['method']}_ok"
        src = header(TESTS[t["method"]]) + f"theorem {thm} : {t['stmt']} := by\n{t['body']}" + \
            f"set_option maxHeartbeats 0 in\n#lh_term_size {thm}\n"
        if t["cert"]:
            src += f"#lh_cert_audit {t['cert']} {t['program']}\n"
        out, wall = check(thm, src)
        rec = {"name": thm, "program": t["program"], "method": t["method"], "using": t["using"],
               "wall_ms": wall, **parse(out, thm)}
        runs.append(rec)
        print(f"{thm}: {rec.get('residual_goals')} residuals, {rec.get('rule_applications')} rules, "
              f"{rec['wall_ms']} ms, checked {rec['checked']}")
    chain = []
    for n in range(lo, hi + 1):
        thm = f"chain{n}_wp_ok"
        src = header(TESTS["wp"]) + \
            f"set_option maxHeartbeats 0 in\ntheorem {thm} : LHL.WP.ProgramProvable safetySpec (chain {n}) := by\n  lh_wp\n" + \
            f"set_option maxHeartbeats 0 in\n#lh_term_size {thm}\n"
        out, wall = check(thm, src)
        rec = {"name": thm, "n": n, "wall_ms": wall, **parse(out, thm)}
        chain.append(rec)
        print(f"{thm}: {rec.get('residual_goals')} residuals, {rec.get('rule_applications')} rules, "
              f"dag {rec.get('term_dag')}, {wall} ms")
    record = {
        "chain": chain,
        "lean_elpi_rev": manifest_rev("lean-elpi"),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lhl_rev": manifest_rev("LHL"),
        "machine": f"{platform.system()} {platform.machine()} {platform.processor()}".strip(),
        "note": "Theorems hold of the programs under LHL's semantics. chain n has no cuts: inferred "
                "assertions and rule applications grow linearly, residual goals and the full term "
                "as 2^(n+1) (one goal per path), as LHL's vc_intros paths do. Chains run without a heartbeat limit (chain 5 and up exceed the default 200000).",
        "runs": runs,
        "totals": {"theorems": len(runs), "checked": sum(r["checked"] for r in runs),
                   "using": sum(r["using"] for r in runs),
                   "intermediate_in_cert": sum(r["intermediate_in_cert"] for r in runs)},
    }
    pathlib.Path(args.out).write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    bad = [r["name"] for r in runs + chain if not r["checked"]]
    bad += [r["name"] + " (invariants != loops)" for r in runs if r["invariants"] != r["loops"]]
    bad += [r["name"] + " (cuts given)" for r in runs if r["cuts_given"] != 0]
    bad += [r["name"] + " (nothing inferred)" for r in runs if r["inferred_total"] == 0]
    if record["totals"]["intermediate_in_cert"] != 0:
        print("FAIL: a certificate holds an intermediate assertion")
        return 1
    if bad:
        print("FAIL: not checked: " + ", ".join(bad))
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
