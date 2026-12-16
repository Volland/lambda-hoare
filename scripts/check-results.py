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


def main() -> int:
    check_s3_route()
    check_s6_route()
    check_results()
    check_successful()
    check_failed()
    print("spike records ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
