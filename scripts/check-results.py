#!/usr/bin/env python3
"""Checks the spike records: bench/results/S<n>.json and their decisions. Standard library only."""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
KEYS = ["lean_elpi_rev", "lean_toolchain", "lhl_rev", "machine", "runs", "spike"]


# @tg: verifies:: [[openspec:lh-workspace#Spike outcomes are recorded#Measurements are machine-readable]]
def check_results() -> None:
    for path in sorted((ROOT / "bench" / "results").glob("S*.json")):
        text = path.read_text()
        record = json.loads(text)
        assert sorted(record) == KEYS, f"{path.name}: keys {sorted(record)}"
        assert list(json.loads(text)) == sorted(record), f"{path.name}: keys not sorted"
        for run in record["runs"]:
            assert "name" in run and "wall_ms" in run, f"{path.name}: run {run}"


def decision(name: str) -> str:
    text = (ROOT / "tg.md" / "decisions.md").read_text()
    m = re.search(rf"^## {re.escape(name)}\n(.*?)(?=^## |\Z)", text, re.S | re.M)
    assert m, f"no decision '{name}'"
    return m.group(1)


# @tg: verifies:: [[openspec:lh-workspace#Spike outcomes are recorded#Successful spike is recorded]]
def check_successful() -> None:
    d = decision("Reflection of LHL syntax by hand")  # S4 printed arrayMax's tree
    assert "Status: accepted" in d and "[[decisions#Two layers in ELPI over the LHL kernel]]" in d


# @tg: verifies:: [[openspec:lh-workspace#Spike outcomes are recorded#Failed spike switches the plan]]
def check_failed() -> None:
    d = decision("Reflection of LHL syntax by hand")  # S2's derive route failed
    assert '<option id="derive" outcome="rejected">' in d and '<option id="by-hand" outcome="chosen">' in d
    assert "openspec/changes/m1-execution-layer" in d


# @tg: verifies:: [[openspec:lh-workspace#Kernel reduction is measured#A switch keeps refutations inside every arm]]
def check_s3_route() -> None:
    d = decision("Refutations by kernel decide confirmed by S3")
    assert '<option id="kernel-decide" outcome="chosen">' in d
    # had S3 switched, explicit derivations would serve the opsem arm only
    for arm in ("arms/wp.json", "hoare.json", "vcgen.json"):
        assert arm in d, f"the S3 decision must name {arm} as forbidding LHL.BigStep.*"


# @tg: verifies:: [[openspec:lh-workspace#LF export of an LLBC fragment#Failure switches Track B to a Lean deep embedding]]
def check_s6_route() -> None:
    d = decision("LLBC semantics as an environment-style LF signature")
    assert '<option id="lf-env" outcome="chosen">' in d
    assert '<option id="s6-lean-deep" outcome="deferred">' in d, "the deep-embedding fallback stays recorded"
    assert "openspec/changes/r1-llbc-semantics" in d


TEXTBOOK_NOT_OK = ["absValB", "arrayMaxA", "averageB", "binarySearchB", "bubbleSortA", "bucketizeB",
                   "divModA", "divSafeB", "gaussSumB", "insertionSortA", "isqrtB", "kadaneB",
                   "matElemB", "max3B", "meanPositiveA", "naiveMatchB", "nestedCountB",
                   "parityLoopB", "powFastA", "reverseInPlaceA", "selectionSortA", "swapIdxB",
                   "transposeB"]


def m2_record() -> dict:
    return json.loads((ROOT / "bench" / "results" / "M2.json").read_text())


# @tg: verifies:: [[openspec:lh-refute#Benchmark refutations#The 23 Textbook negatives are the expected set]]
def check_m2_textbook() -> None:
    lhl = ROOT / ".lake" / "packages" / "LHL"
    expected = json.loads((lhl / "refs" / "textbook" / "expected.json").read_text())
    assert sorted(k for k, v in expected.items() if v == "not_ok") == TEXTBOOK_NOT_OK
    stmts = {}
    for line in (lhl / "tasks" / "textbook" / "statements.jsonl").read_text().splitlines():
        rec = json.loads(line)
        for thm in rec["offered"]:
            if thm["name"].endswith("_not_ok"):
                stmts[thm["name"]] = thm["type"]
    tests = "".join(p.read_text() for p in sorted((ROOT / "tests" / "RefuteTextbook").glob("*.lean")))
    for name in TEXTBOOK_NOT_OK:
        mod = name[0].upper() + name[1:]
        want = f"¬LHL.Holds LHL.Bench.Textbook.{mod}.spec LHL.Bench.Textbook.{mod}.program"
        assert stmts[f"LHL.Task.{name}_not_ok"] == want, name
        assert f"theorem {name}_not_ok : ¬ LHL.Holds LHL.Bench.Textbook.{mod}.spec " \
               f"LHL.Bench.Textbook.{mod}.program" in tests, f"tests/RefuteTextbook lacks {name}"
    m2 = m2_record()
    assert m2["totals"]["textbook_not_ok"] == "23/23"
    for name in TEXTBOOK_NOT_OK:
        rec = m2["tasks"][f"textbook/{name}"]
        assert rec["status"] == "refuted" and {"entry", "fuel", "tier", "total_abs", "wall_ms"} <= set(rec)


# @tg: verifies:: [[openspec:lh-refute#Benchmark refutations#SVD negatives are measured, not required]]
def check_m2_svd() -> None:
    lhl = ROOT / ".lake" / "packages" / "LHL"
    expected = json.loads((lhl / "refs" / "svd" / "expected.json").read_text())
    svd = sorted(k for k, v in expected.items() if v == "not_ok")
    m2 = m2_record()
    for name in svd:
        rec = m2["tasks"][f"svd/{name}"]
        # never "correct": a task is refuted or not refuted, with its failure report
        assert rec["status"] in ("refuted", "not refuted"), name
        if rec["status"] == "not refuted":
            assert rec.get("failure"), f"{name}: no failure report"
    n = sum(m2["tasks"][f"svd/{k}"]["status"] == "refuted" for k in svd)
    assert m2["totals"]["svd_not_ok"] == f"{n}/{len(svd)}"
    assert "not correct" in m2["note"]


def main() -> int:
    check_s3_route()
    check_s6_route()
    check_results()
    check_successful()
    check_failed()
    check_m2_textbook()
    check_m2_svd()
    print("spike records ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
