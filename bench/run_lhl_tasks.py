#!/usr/bin/env python3
"""λHoare on LHL's tasks, graded by LHL's grader (M5).

    python3 -I bench/run_lhl_tasks.py export  [--arm A] [--bench B]   # export round trip only
    python3 -I bench/run_lhl_tasks.py nollm   [--arm A] [--bench B]   # export, splice, grade
    python3 -I bench/run_lhl_tasks.py llm                              # the gated LLM queue
    python3 -I bench/run_lhl_tasks.py summary                          # tables from the records
    python3 -I bench/run_lhl_tasks.py conc    [--bench B]             # conc-rg: lh_rg, export, grade (M6b)
    python3 -I bench/run_lhl_tasks.py --family textbook --arm vcgen --bench clamp --region R.lean

Tasks come from LHL's `tasks/manifest.jsonl`.  A region replaces only the text between the
template's `-- !task @start` and `-- !task @end` lines; a region holding a marker line is refused
before any Lean runs.  The spliced file is graded by LHL's own grader (`lhlrun.grade.Grader`:
`lhl-elab`, `lhl-check` C1–C7, comparator), unchanged, at the pinned commit; only its verdict
counts (decision "Grading runs LHL's grader unchanged").

The no-LLM part proves each positive Textbook bench from its committed certificate
(`certs/textbook/<bench>.lean`) with `lh_wp`, `lh_hoare` or `lh_vcgen` and prints the proof with
`lh_export` (decision "Export prints scripts with explicit intermediate assertions").  The `lh`
arm is graded in the hoare arm (decision "The lh arm is graded in the Hoare arm"); without an
LLM it runs the same tactic as the hoare arm, so its records copy the hoare grade.

"Not refuted" ≠ "correct", and "not solved" ≠ "incorrect": an unsolved task here means that the
certificate and λHoare's automation did not produce a proof LHL accepts, nothing more.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL = ROOT / ".lake" / "packages" / "LHL"
RESULTS = ROOT / "bench" / "results"
WORK = ROOT / ".lake" / "m5"
LIBRARY_SHA = "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"
START, END = "-- !task @start", "-- !task @end"
ARMS = ("lh", "wp", "hoare", "vcgen")
TACTIC = {"wp": "lh_wp", "hoare": "lh_hoare", "vcgen": "lh_vcgen"}
BLOCKED = "llm evaluation blocked: no accepted decision on LHL license terms (HANDOVER §11)"
NOT_PERMITTED = ("llm evaluation blocked: the accepted decision on LHL license terms says "
                 "`llm_evaluation: not-permitted` (HANDOVER §11)")


# --- tasks ------------------------------------------------------------------------------------

def manifest(lhl: pathlib.Path = LHL) -> list[dict]:
    return [json.loads(line) for line in (lhl / "tasks" / "manifest.jsonl").read_text().splitlines() if line.strip()]


def select(tasks: list[dict], family: str | None = None, arm: str | None = None,
           bench: str | None = None) -> list[dict]:
    return [t for t in tasks if (family is None or t["family"] == family)
            and (arm is None or t["arm"] == arm) and (bench is None or t["bench"] == bench)]


def positive_benches(lhl: pathlib.Path = LHL) -> list[str]:
    expected = json.loads((lhl / "refs" / "textbook" / "expected.json").read_text())
    return sorted(b for b, v in expected.items() if v == "ok")


# --- splice and grade -------------------------------------------------------------------------

class MarkerError(ValueError):
    """A region holding a task marker line."""


# @tg: implements:: [[openspec:lh-bench#Splicing and grading through LHL's grader]]
def splice(template: str, region: str) -> str:
    """The template with its task region replaced by `region`; refuses a region with a marker."""
    for line in region.splitlines():
        if line.strip().startswith("-- !task"):
            raise MarkerError(f"the region holds a marker line: {line.strip()!r}")
    lines = template.split("\n")
    starts = [i for i, l in enumerate(lines) if l.strip() == START]
    ends = [i for i, l in enumerate(lines) if l.strip() == END]
    if len(starts) != 1 or len(ends) != 1 or starts[0] > ends[0]:
        raise ValueError("the template has no single task region")
    body = region.rstrip("\n").split("\n")
    return "\n".join(lines[:starts[0] + 1] + body + lines[ends[0]:])


def region_of(text: str) -> str:
    """The task region of a spliced file (or of a template)."""
    lines = text.split("\n")
    s = next((i for i, l in enumerate(lines) if l.strip() == START), None)
    e = next((i for i, l in enumerate(lines) if l.strip() == END), None)
    if s is None or e is None:
        return text
    return "\n".join(lines[s + 1:e])


def ident(task: dict) -> str:
    return f"{task['family']}/{task['arm']}/{task['bench']}"


def provenance() -> dict:
    def git(*args: str) -> str:
        try:
            return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            return "unknown"
    toolchain = (ROOT / "lean-toolchain").read_text().strip() if (ROOT / "lean-toolchain").exists() else "unknown"
    manifest_pkgs = json.loads((ROOT / "lake-manifest.json").read_text()).get("packages", [])
    elpi = next((p.get("rev", "unknown") for p in manifest_pkgs if p.get("name", "").lower().replace("-", "") == "leanelpi"), "unknown")
    return {"protocol": "1", "toolchain": toolchain, "library_sha": LIBRARY_SHA,
            "lambda_hoare_sha": git("rev-parse", "HEAD"), "lean_elpi": elpi, "cli_version": None,
            "model": None, "python": sys.version.split()[0], "sandbox": "unconfined (native, no-LLM)"}


def record(task: dict, grade: dict | None, *, arm: str | None = None, adapter: str = "lh-nollm",
           stop: str = "submitted", reason: str | None = None, extra: dict | None = None) -> dict:
    """One `lhl-attempt/1` line.  `grade` is the grader's JSON (None when nothing was graded)."""
    g = grade or {}
    rec = {"schema": "lhl-attempt/1", "run_id": None, "task": task["bench"], "family": task["family"],
           "arm": arm or task["arm"], "sample": 0, "attempt": 1, "retries": [],
           "adapter": adapter, "model": None, "wire": None, "condition": "nollm",
           "verdict": g.get("verdict", "fail"), "proved": g.get("proved"),
           "reason": g.get("reason", reason) if grade else reason,
           "checks": g.get("checks"), "axioms": g.get("axioms"),
           "tokens": {"in": None, "out": None, "cached_in": None, "reasoning": None},
           "wall_s": None, "model_s": 0.0, "lean_s": g.get("lean_s"), "grade_s": g.get("grade_s"),
           "overload_wait_s": 0.0, "checker_calls": 0, "checker_budget": 25,
           "heartbeats": g.get("heartbeats"), "grade_reused": g.get("grade_reused"), "stop": stop,
           "final_sha256": g.get("final_sha256"), "cache_key": g.get("cache_key"),
           "provenance": provenance()}
    if extra:
        rec.update(extra)
    return rec


# @tg: implements:: [[openspec:lh-bench#Splicing and grading through LHL's grader]]
def grade_region(task: dict, region: str, grader=None) -> dict:
    """Splice `region` into the task's template and grade it with LHL's grader: its JSON, or a
    `fail`/`markers` result when the region holds a marker line (no Lean runs)."""
    template = (LHL / task["template"]).read_text()
    try:
        final = splice(template, region)
    except MarkerError as e:
        return {"verdict": "fail", "proved": None, "reason": "markers", "checks": None, "axioms": None,
                "diagnostics": str(e)}
    if grader is None:
        sys.path.insert(0, str(ROOT / "bench"))
        import grader as G  # noqa: PLC0415
        grader, t = G.grader(), G.task(ident(task))
    else:
        t = task
    res = grader.final(t, final)
    out = res.to_json() if hasattr(res, "to_json") else dict(res)
    out.pop("comparator", None)
    return out


# --- export -----------------------------------------------------------------------------------

def cert_index() -> dict:
    p = ROOT / "certs" / "textbook" / "INDEX.json"
    return json.loads(p.read_text()) if p.exists() else {}


def driver_source(task: dict, out: pathlib.Path, using: str | None = None) -> str:
    """A Lean file proving the task's `_ok` statement with λHoare and exporting the region
    (`using`: a residual tactic, for the unification probes only)."""
    template = (LHL / task["template"]).read_text()
    imports = re.findall(r"^import (\S+)", template, re.M)
    stmt = re.search(r"theorem\s+\w+_ok\s*:\s*(.*?)\s*:=\s*by", template, re.S)
    if not stmt:
        raise ValueError(f"{task['template']}: no `_ok` theorem")
    bench = task["bench"]
    tac = TACTIC[task["arm"]]
    lines = [f"import {m}" for m in imports] + ["import LambdaHoare", f"import textbook.{bench}", "",
             "set_option maxHeartbeats 4000000", "", "open LHL LHL.Bench.Textbook", "",
             f"theorem lh_driver_{bench} : {stmt.group(1)} := by",
             f'  lh_export arm:={task["arm"]} template:="{LHL / task["template"]}" out:="{out}" '
             f"{tac} cert:=LambdaHoare.Certs.Textbook.{bench}.cert" + (" using" if using else "")]
    if using:
        lines += ["    " + l for l in using.strip("\n").splitlines()]
    return "\n".join(lines + [""])


def export_one(task: dict, timeout_s: int = 1200, using: str | None = None) -> dict:
    """Run λHoare's tactic and `lh_export` on one task: the region, or the failure."""
    sub = "probe" if using else task["arm"]
    d = WORK / "drivers" / sub
    d.mkdir(parents=True, exist_ok=True)
    out = WORK / "regions" / sub / f"{task['bench']}.lean"
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists():
        out.unlink()
    src = d / f"{task['bench']}.lean"
    src.write_text(driver_source(task, out, using))
    t0 = time.time()
    try:
        p = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, capture_output=True, text=True,
                           timeout=timeout_s)
        text, code = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired:
        text, code = f"timeout after {timeout_s} s", -1
    wall = round(time.time() - t0, 1)
    errors = [l for l in text.splitlines() if ": error" in l]
    if code == 0 and not errors and out.exists():
        return {"ok": True, "region": out.read_text(), "wall_s": wall}
    first = text[text.find(": error"):] if ": error" in text else text
    m = re.search(r"rule:\s+(.*)", first)
    e = re.search(r"entry:\s+(.*)", first)
    return {"ok": False, "region": None, "wall_s": wall, "rule": m.group(1).strip() if m else None,
            "entry": e.group(1).strip() if e else None, "error": first[:4000]}


# --- conc-rg (M6b) ----------------------------------------------------------------------------

#: The conc-rg benches λHoare proves: the certificate's module, its library file (the region's
#: lemmas, between `@region` markers), the certificate, and the reference proof.
CONC_RG = {
    "parallelQuickSort": ("conc.parallelQuickSort", "certs/conc/parallelQuickSort.lean",
                          "LambdaHoare.Cert.Conc.parallelQuickSort.rg"),
    "gcCoarse": ("conc.gcCoarse", "certs/conc/gcCoarse/Lib.lean", "LambdaHoare.Cert.Conc.gcCoarse.rg"),
}


def conc_driver_source(task: dict, out: pathlib.Path) -> str:
    """A Lean file proving a conc-rg task's `_ok` statement with `lh_rg_export`."""
    module, lib, cert = CONC_RG[task["bench"]]
    template = (LHL / task["template"]).read_text()
    imports = re.findall(r"^import (\S+)", template, re.M)
    stmt = re.search(r"theorem\s+\w+_ok\s*:\s*(.*?)\s*:=\s*by", template, re.S)
    if not stmt:
        raise ValueError(f"{task['template']}: no `_ok` theorem")
    return "\n".join([f"import {m}" for m in imports] + ["import LambdaHoare", f"import {module}", "",
        "set_option maxHeartbeats 4000000", "",
        f"theorem lh_driver_{task['bench']} : {stmt.group(1)} := by",
        f'  lh_rg_export template:="{LHL / task["template"]}" lib:="{lib}" out:="{out}" (cert := {cert})', ""])


def conc_sizes(bench: str, region: str) -> dict:
    """Lines of the certificate (library and certificate files, comments and blank lines out),
    of the script `lh_rg` wrote, and of Meta's reference region."""
    module, lib, _ = CONC_RG[bench]
    def code_lines(text: str) -> int:
        text = re.sub(r"/-.*?-/", "", text, flags=re.S)
        return sum(1 for l in text.splitlines() if l.strip() and not l.strip().startswith("--"))
    files = {ROOT / lib, ROOT / "certs" / (module.replace(".", "/") + ".lean")}
    cert = sum(code_lines(f.read_text()) for f in files)
    script = region.split(":= by", )[-1] if ":= by" in region else ""
    ref = LHL / "refs" / "blogpost" / "conc-rg" / f"{bench}.lean"
    return {"certificate_lines": cert, "script_lines": code_lines(script),
            "region_lines": code_lines(region),
            "reference_lines": code_lines(region_of(ref.read_text())) if ref.exists() else None}


# @tg: implements:: [[openspec:lh-conc#Concurrent benchmark proofs]]
def conc(benches: list[str] | None = None, grader=None, export=None) -> int:
    """Prove, export and grade the conc-rg benches; write `bench/results/M6b.json`.
    "Not refuted" ≠ "correct": a pass is a theorem about the program under LHL's semantics."""
    tasks = {t["bench"]: t for t in select(manifest(), "blogpost", "conc-rg")}
    rows = {}
    for bench in benches or list(CONC_RG):
        task = tasks[bench]
        ex = (export or conc_export_one)(task)
        if not ex["ok"]:
            rows[bench] = {"verdict": "unsolved", "reason": "export", "error": ex.get("error", "")[:2000]}
            continue
        g = grade_region(task, ex["region"], grader)
        # the grader is the only judge: anything but `pass` counts as unsolved
        rows[bench] = {"verdict": g.get("verdict"), "solved": g.get("verdict") == "pass",
                       "reason": g.get("reason"), "checks": g.get("checks"), "axioms": g.get("axioms"),
                       "wall_s": ex.get("wall_s"), **conc_sizes(bench, ex["region"])}
    out = {"milestone": "M6b", "arm": "conc-rg", "provenance": provenance(), "benches": rows,
           "note": "A pass is lhl-check's verdict on a kernel-checked theorem about the program under "
                   "LHL's semantics; the certificates take their lemma libraries from Meta's reference "
                   "proofs (decision M5)."}
    if export is None:
        (RESULTS / "M6b.json").write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(json.dumps({b: {k: r.get(k) for k in ("verdict", "certificate_lines", "script_lines", "reference_lines")}
                      for b, r in rows.items()}, indent=2))
    return 0 if all(r.get("solved") for r in rows.values()) else 1


def conc_export_one(task: dict, timeout_s: int = 1800) -> dict:
    d = WORK / "drivers" / "conc-rg"
    d.mkdir(parents=True, exist_ok=True)
    out = WORK / "regions" / "conc-rg" / f"{task['bench']}.lean"
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists():
        out.unlink()
    src = d / f"{task['bench']}.lean"
    src.write_text(conc_driver_source(task, out))
    t0 = time.time()
    try:
        p = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, capture_output=True, text=True,
                           timeout=timeout_s)
        text, code = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired:
        text, code = f"timeout after {timeout_s} s", -1
    wall = round(time.time() - t0, 1)
    if code == 0 and ": error" not in text and out.exists():
        return {"ok": True, "region": out.read_text(), "wall_s": wall}
    return {"ok": False, "region": None, "wall_s": wall, "error": text[text.find(": error"):][:4000]}


# --- the intermediate assertion measure -------------------------------------------------------

# @tg: implements:: [[openspec:lh-bench#Intermediate assertion inference measure]]
def unif_counts(region: str) -> dict:
    """Rule nodes of an exported `lh_hoare` proof, and where its intermediate assertions came from.
    The backward rules need one intermediate assertion each: `seq_bw`'s `R`, written out in the
    region.  λHoare certificates hold no intermediate assertion (cuts are refused,
    `LambdaHoare/Cert.lean`), so every `R` was found by unification: `candidate` is 0 here."""
    seq = len(re.findall(r"LHL\.Hoare\.(?:HoareP\.)?seq(?:_bw)?\b", region))
    ite = len(re.findall(r"LHL\.Hoare\.(?:HoareP\.)?ite(?:_bw)?\b", region))
    loop = len(re.findall(r"LHL\.Hoare\.(?:HoareP\.whileDo|while_bw)\b", region))
    assertions = len(re.findall(r"\(R := ", region))
    return {"seq": seq, "ite": ite, "whileDo": loop, "unified": assertions, "candidate": 0}


# Unification probes: benches whose certificate leaves arithmetic the default closers miss, proved
# with a residual `using` tactic only to count the rule nodes and intermediate assertions of an
# `lh_hoare` proof. A probe is not an attempt: it never counts as solved.
UNIF_PROBES = ROOT / "bench" / "unif_probes.json"


def probe_regions(benches: list[str]) -> dict[str, str]:
    probes = json.loads(UNIF_PROBES.read_text()) if UNIF_PROBES.exists() else {}
    probes = {b: tac for b, tac in probes.items() if b in benches}
    tasks = {t["bench"]: t for t in select(manifest(), family="textbook", arm="hoare")}
    out = {}
    for b, tac in sorted(probes.items()):
        ex = export_one(tasks[b], using=tac)
        if not ex["ok"]:
            raise RuntimeError(f"unification probe {b} failed: {ex.get('error', '')[:600]}")
        out[b] = ex["region"]
    return out


def unif_file(regions: dict[str, str], probes: dict[str, str] | None = None) -> dict:
    benches = {b: unif_counts(r) for b, r in sorted(regions.items())}
    for b, r in sorted((probes or {}).items()):
        if b not in benches:
            benches[b] = {**unif_counts(r), "probe": True}
    return {"schema": "lh-m5-unif/1", "benches": benches,
            "totals": {k: sum(v[k] for v in benches.values()) for k in ("seq", "ite", "whileDo", "unified", "candidate")}}


# --- the parts --------------------------------------------------------------------------------

def reference_sizes() -> dict:
    """Meta's reference per bench: arm, `RESULTS.tsv` lines and region characters."""
    out = {}
    for arm in ("vcgen", "wp"):
        tsv = LHL / "refs" / "textbook" / arm / "RESULTS.tsv"
        if not tsv.exists():
            continue
        rows = [l.split("\t") for l in tsv.read_text().splitlines()[1:] if l.strip()]
        for r in rows:
            f = LHL / "refs" / "textbook" / arm / f"{r[0]}.lean"
            chars = len(region_of(f.read_text())) if f.exists() else None
            out.setdefault(r[0], {"arm": arm, "lines": int(r[4]), "chars": chars, "heartbeats": int(r[3])})
    return out


def cert_size(bench: str) -> int | None:
    p = ROOT / "certs" / "textbook" / f"{bench}.lean"
    if not p.exists():
        return None
    text = p.read_text()
    body = text.split("open LHL", 1)[-1]
    return len(re.sub(r"/-.*?-/", "", body, flags=re.S).strip())


#: Sources that do not change a proof or its region: the commands, the audit, the refuter,
#: the execution layer, and the export's test-only injection hook lives in Export.lean, whose
#: printing does change regions and so is kept.
STAMP_SKIP = {"Audit.lean", "Refute.lean", "Run.lean", "Reify.lean", "Exec.lean", "Opsem.lean"}
# The concurrent layer (M6) is not used by the sequential tactics.
STAMP_SKIP_DIRS = {"Conc"}
STAMP_SKIP_PREFIX = "lh_conc"


def task_stamp(task: dict) -> str:
    """What a task's result depends on: the certificate, the driver, λHoare's sources, the pin."""
    h = hashlib.sha256(LIBRARY_SHA.encode())
    cert = ROOT / "certs" / "textbook" / f"{task['bench']}.lean"
    h.update(cert.read_bytes() if cert.exists() else b"")
    h.update(driver_source(task, pathlib.Path("out")).encode())
    for p in sorted([*(ROOT / "LambdaHoare").rglob("*.lean"), *(ROOT / "elpi").glob("*.elpi")]):
        if p.name in STAMP_SKIP or p.name.startswith(STAMP_SKIP_PREFIX) or \
                STAMP_SKIP_DIRS & set(p.relative_to(ROOT).parts):
            continue
        h.update(p.read_bytes())
    return h.hexdigest()


def run_tasks(arms: list[str], benches: list[str], grade: bool, jobs: int, reuse: bool = True) -> list[dict]:
    tasks = {(t["arm"], t["bench"]): t for t in select(manifest(), family="textbook")}
    index = cert_index()
    todo = []
    for arm in arms:
        if arm == "lh":
            continue  # copied from the hoare grade
        for b in benches:
            todo.append(tasks[(arm, b)])
    results: dict[tuple[str, str], dict] = {}

    def work(task: dict) -> tuple[tuple[str, str], dict]:
        key = (task["arm"], task["bench"])
        cache = WORK / "results" / task["arm"] / f"{task['bench']}.json"
        stamp = task_stamp(task)
        if reuse and cache.exists():
            old = json.loads(cache.read_text())
            if old.get("stamp") == stamp and (old["grade"] is not None or not grade or not old["export"]["ok"]):
                return key, old
        res = fresh(task)
        res["stamp"] = stamp
        cache.parent.mkdir(parents=True, exist_ok=True)
        cache.write_text(json.dumps(res))
        return key, res

    def fresh(task: dict) -> dict:
        info = index.get(task["bench"], {})
        if info.get("source") == "none" or not (ROOT / "certs" / "textbook" / f"{task['bench']}.lean").exists():
            return {"export": {"ok": False, "rule": None, "entry": None,
                    "error": f"no certificate: {info.get('reason', 'missing')}"}, "grade": None}
        ex = export_one(task)
        g = grade_region(task, ex["region"]) if (grade and ex["ok"]) else None
        return {"export": ex, "grade": g}

    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        for key, res in pool.map(work, todo):
            results[key] = res
            ok = res["grade"]["verdict"] if res["grade"] else ("exported" if res["export"]["ok"] else "unsolved")
            print(f"{key[0]:6} {key[1]:22} {ok}", flush=True)
    recs = []
    for (arm, b), res in sorted(results.items()):
        recs.append((arm, b, res))
        if arm == "hoare" and "lh" in arms:
            recs.append(("lh", b, res))
    return recs


# @tg: implements:: [[openspec:lh-bench#Deterministic evaluation without an LLM]]
def nollm(arms: list[str], benches: list[str], jobs: int, grade: bool = True) -> int:
    tasks = {(t["arm"], t["bench"]): t for t in select(manifest(), family="textbook")}
    rows = run_tasks(arms, benches, grade, jobs)
    refs = reference_sizes()
    index = cert_index()
    out_dir = RESULTS / "M5-nollm"
    out_dir.mkdir(parents=True, exist_ok=True)
    per: dict = {}
    unif: dict = {}
    lines = []
    for arm, b, res in rows:
        ex, g = res["export"], res["grade"]
        task = tasks[("hoare" if arm == "lh" else arm, b)]
        solved = bool(g and g.get("verdict") == "pass")
        reason = None if solved else ("not exported" if not ex["ok"] else (g or {}).get("reason"))
        if grade:
            lines.append(record(task, g, arm=arm, reason=reason,
                                extra={"graded_in": "hoare" if arm == "lh" else arm,
                                       "export": {k: ex.get(k) for k in ("ok", "rule", "entry", "wall_s")}}))
        per.setdefault(arm, {})[b] = {
            "solved": solved, "exported": ex["ok"],
            "verdict": (g or {}).get("verdict"), "rule": ex.get("rule"), "entry": ex.get("entry"),
            "certificate_chars": cert_size(b), "invariants": index.get(b, {}).get("invariants"),
            "cuts_dropped": index.get(b, {}).get("cuts_dropped", 0),
            "certificate_source": index.get(b, {}).get("source"),
            "region_chars": len(region_of("-- !task @start\n" + ex["region"] + "\n-- !task @end")) if ex["ok"] else None,
            "axioms": (g or {}).get("axioms"), "heartbeats": (g or {}).get("heartbeats"),
            "reference": refs.get(b)}
        if arm == "hoare" and ex["ok"]:
            unif[b] = ex["region"]
    summary = {a: {"solved": sum(1 for v in per[a].values() if v["solved"]), "attempted": len(per[a])}
               for a in per}
    result = {"schema": "lh-m5-nollm/1", "library_sha": LIBRARY_SHA, "denominator": len(positive_benches()),
              "summary": summary, "arms": per,
              "note": "Unsolved means the committed certificate and λHoare's automation gave no proof LHL "
                      "accepts; it says nothing about the program. Solved means LHL's grader returned pass."}
    if grade:
        (out_dir / "attempts.jsonl").write_text("".join(json.dumps(l, sort_keys=True) + "\n" for l in lines))
        (RESULTS / "M5-nollm.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        (RESULTS / "M5-unif.json").write_text(json.dumps(unif_file(unif, probe_regions(sorted({b for _, b, _ in rows}))), indent=2,
                                                         sort_keys=True) + "\n")
    for a, s in summary.items():
        print(f"{a}: {s['solved']}/{result['denominator']} solved ({s['attempted']} attempted)")
    return 0


# @tg: implements:: [[openspec:lh-bench#LLM evaluation is gated on a license decision]]
def llm_gate(decisions: pathlib.Path = ROOT / "tg.md" / "decisions.md") -> tuple[bool, str]:
    """Open only when an accepted decision on LHL's license terms says `llm_evaluation: permitted`."""
    text = decisions.read_text() if decisions.exists() else ""
    sections = re.split(r"^## ", text, flags=re.M)[1:]
    for s in sections:
        m = re.search(r"`llm_evaluation:\s*([a-z-]+)`", s)
        if not m:
            continue
        if not re.search(r"^Status:\s*accepted", s, re.M):
            continue
        if m.group(1) == "permitted":
            return True, "llm evaluation permitted by an accepted decision"
        return False, NOT_PERMITTED
    return False, BLOCKED


def llm(argv: list[str]) -> int:
    ok, msg = llm_gate()
    if not ok:
        print(msg, file=sys.stderr)
        return 2
    sys.path.insert(0, str(ROOT / "bench"))
    from agent import queue  # noqa: PLC0415
    return queue.main(argv)


# The scope of the results, as the README's *Benchmarks* section states it (checked by
# bench/tests/test_commands.py against the README).
# @tg: implements:: [[openspec:lh-bench#Scope statement in the README]]
SCOPE = ("Scope: 61 positive Textbook tasks, one sample per task; any LLM run uses one Sonnet model "
         "through headless Claude Code, a harness that replaces lhlrun, so pass rates are not "
         "comparable with Meta's.")


def summary() -> int:
    p = RESULTS / "M5-nollm.json"
    if not p.exists():
        print("no M5-nollm.json: run `nollm` first", file=sys.stderr)
        return 1
    r = json.loads(p.read_text())
    print(f"No-LLM evaluation, {r['denominator']} positive Textbook benches (LHL @{r['library_sha'][:7]})")
    print(f"{'arm':6} {'solved':>7}")
    for a in ARMS:
        if a in r["summary"]:
            print(f"{a:6} {r['summary'][a]['solved']:>4}/{r['denominator']}")
    q = RESULTS / "M5-llm" / "attempts.jsonl"
    print("LLM evaluation: " + (f"{len(q.read_text().splitlines())} attempts recorded" if q.exists()
                                 else "not run (gated: see tg.md/decisions.md)"))
    print(SCOPE)
    return 0


# @tg: implements:: [[openspec:lh-bench#One command per evaluation part]]
def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("part", nargs="?", choices=["export", "nollm", "llm", "summary", "conc"])
    ap.add_argument("--family", default="textbook")
    ap.add_argument("--arm", action="append")
    ap.add_argument("--bench", action="append")
    ap.add_argument("--region", help="grade this region file for one task (no part)")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 3))
    args, rest = ap.parse_known_args(argv)
    if args.part == "llm":
        return llm(rest)
    if args.part == "summary":
        return summary()
    if args.part == "conc":
        return conc(args.bench)
    if args.part is None:
        if not (args.region and args.arm and args.bench):
            ap.error("give a part, or --arm, --bench and --region to grade one region")
        task = select(manifest(), args.family, args.arm[0], args.bench[0])[0]
        g = grade_region(task, pathlib.Path(args.region).read_text())
        rec = record(task, g, adapter="lh-region", reason=g.get("reason"))
        out = RESULTS / "M5-region" / "attempts.jsonl"
        out.parent.mkdir(parents=True, exist_ok=True)
        with out.open("a") as f:
            f.write(json.dumps(rec, sort_keys=True) + "\n")
        print(json.dumps({k: rec[k] for k in ("task", "arm", "verdict", "reason", "checks", "axioms")}))
        return 0 if rec["verdict"] == "pass" else 1
    arms = args.arm or list(ARMS)
    benches = args.bench or [b for b in positive_benches()]
    if args.part == "export":
        rows = run_tasks([a for a in arms if a != "lh"], benches, grade=False, jobs=args.jobs)
        bad = [(a, b) for a, b, r in rows if not r["export"]["ok"]]
        print(f"{len(rows) - len(bad)}/{len(rows)} exported and round-tripped")
        return 0
    return nollm(arms, benches, args.jobs)


if __name__ == "__main__":
    sys.exit(main())
