#!/usr/bin/env python3
# @tg: implements:: [[openspec:rs-std-contracts#Conformance against real std]]
"""Conformance of the assumed `std` contracts against the real `std` (R4).

`rust/tests/std-conformance` calls every function the contract library covers on 200 seeded inputs
per contract and type, and writes the events; this script runs it natively and under
`cargo miri test`, compares the two recordings byte by byte, and lets Lean evaluate each contract's
`check` on every event (`#lh_rs_check_events`). It also checks the kept regressions.

A failed event means the contract is wrong: the real std wins. No failure is evidence on these
inputs; it does not show that a contract is complete, or right on other inputs.

  python3 -I scripts/run-std-conformance.py [--seed N] [--no-miri] [--out bench/results/R4-std.json]

Needs cargo, the nightly toolchain with Miri named in MIRI_TOOLCHAIN (default nightly-2026-11-25)
and a built `LambdaHoareRust.Std.Report` in rust/.
"""
import json
import os
import pathlib
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parents[1]
RUST = ROOT / "rust"
CRATE = RUST / "tests" / "std-conformance"
WORK = RUST / ".lake" / "std-conformance"
MIRI = os.environ.get("MIRI_TOOLCHAIN", "nightly-2026-11-25")
OK = re.compile(r"std conformance: (\S+): (\d+) events pass, (\d+) of them inside pre")


def record(cmd, seed, dest, extra=None, jobs=1):
    """Runs the harness's tests with `cmd`, in `jobs` processes, writing its events to `dest`."""
    dest.mkdir(parents=True, exist_ok=True)
    for old in dest.glob("*.json"):
        old.unlink()
    env = dict(os.environ, LH_SEED=str(seed), LH_EVENTS_DIR=str(dest), **(extra or {}))

    def fail(p):
        sys.exit(f"std conformance: {' '.join(cmd)} failed:\n{p.stdout[-2000:]}{p.stderr[-2000:]}")

    # the listing also builds, so that the processes below do not wait for each other
    ls = subprocess.run([*cmd, "--", "--list"], cwd=CRATE, env=env, capture_output=True, text=True)
    tests = re.findall(r"(?m)^(\w+): test$", ls.stdout)
    if ls.returncode != 0 or not tests:
        fail(ls)

    def part(k):
        return subprocess.run([*cmd, "--", "--exact", *tests[k::jobs]], cwd=CRATE, env=env,
                              capture_output=True, text=True)
    with ThreadPoolExecutor(jobs) as pool:
        for p in pool.map(part, range(jobs)):
            if p.returncode != 0:
                fail(p)
    return {p.name: p.read_text() for p in sorted(dest.glob("*.json"))}


def lean_check(files):
    """`#lh_rs_check_events` on every file; returns (rows, errors)."""
    lines = ["import LambdaHoareRust.Std.Report", "open LambdaHoare.Rust.Llbc"]
    first = len(lines) + 1
    for path in files:
        contract = json.loads(path.read_text())["contract"]
        lines.append(f'#lh_rs_check_events (LambdaHoare.Rust.Std.{contract}) "{path}"')
    src = WORK / "Check.lean"
    src.write_text("\n".join(lines) + "\n")
    run = subprocess.run(["lake", "env", "lean", "--json", str(src)], cwd=RUST,
                         capture_output=True, text=True)
    rows, errors = [], [run.stderr.strip()] if run.stderr.strip() else []
    for line in run.stdout.splitlines():
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            errors.append(line)
            continue
        k = m["pos"]["line"] - first
        ok = OK.search(m["data"])
        if m["severity"] == "information" and ok and 0 <= k < len(files):
            rows.append({"contract": json.loads(files[k].read_text())["contract"],
                         "file": files[k].name, "events": int(ok.group(2)),
                         "inside_pre": int(ok.group(3))})
        else:
            errors.append(f"{files[k].name if 0 <= k < len(files) else src.name}: {m['data']}")
    if len(rows) + len(errors) < len(files):
        errors.append(f"Lean reported {len(rows)} of {len(files)} files")
    return rows, errors


def main(argv):
    seed, miri, out = 0, True, None
    args = iter(argv)
    for a in args:
        if a == "--seed":
            seed = int(next(args))
        elif a == "--no-miri":
            miri = False
        elif a == "--out":
            out = pathlib.Path(next(args))
        else:
            sys.exit(__doc__)
    native = record(["cargo", "test", "-q", "--test", "events"], seed, WORK / "native")
    errors = []
    if miri:
        under = record(["cargo", f"+{MIRI}", "miri", "test", "-q", "--test", "events"], seed,
                       WORK / "miri", {"MIRIFLAGS": "-Zmiri-disable-isolation"}, jobs=4)
        errors += [f"native and Miri recordings differ: {n}" for n in sorted(native | under)
                   if native.get(n) != under.get(n)]
    files = [WORK / "native" / n for n in native]
    files += sorted((CRATE / "events" / "regressions").glob("*.json"))
    rows, bad = lean_check(files)
    errors += bad
    # every contract a path maps to must have been tested
    mapped = set(re.findall(r'(?m)^lh\.rs\.std\.contract "[^"]*" \[[^\]]*\] "([^"]+)"',
                            (RUST / "elpi" / "lh_rs_std.elpi").read_text()))
    tested = {r["contract"].split()[0] for r in rows}
    if not mapped:
        errors.append("no clause found in lh_rs_std.elpi")
    errors += [f"no events for the mapped contract {c}" for c in sorted(mapped - tested)]
    total = sum(r["events"] for r in rows)
    inside = sum(r["inside_pre"] for r in rows)
    contracts = sorted({r["contract"].split()[0] for r in rows})
    for e in errors:
        print(e)
    print(f"std conformance: {len(contracts)} contracts, {len(rows)} files, {total} events, "
          f"{inside} inside pre, {len(errors)} errors (seed {seed}, native"
          f"{' and Miri' if miri else ' only'}); tested, not proved complete")
    if out:
        out.write_text(json.dumps(
            {"seed": seed, "miri": MIRI if miri else None, "contracts": contracts, "files": rows,
             "events": total, "inside_pre": inside, "errors": errors}, indent=1, sort_keys=True) + "\n")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
