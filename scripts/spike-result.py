#!/usr/bin/env python3
# @tg: implements:: [[openspec:lh-workspace#Spike outcomes are recorded]]
"""Write bench/results/S<n>.json for a spike, with sorted keys.

Usage: spike-result.py S3 runs.json   (runs.json: a JSON list of {name, wall_ms[, heartbeats]})
       spike-result.py S3 -            (runs read from stdin)
       spike-result.py S3 a.log b.log  (the `MEASURE {json}` lines `#measure` prints)
Standard library only.
"""
import json
import pathlib
import platform
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def manifest_rev(name: str) -> str:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        if pkg["name"].strip("«»") == name:
            return pkg["rev"]
    raise SystemExit(f"package {name} not in lake-manifest.json")


def main() -> None:
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    spike, srcs = sys.argv[1], sys.argv[2:]
    if srcs[0].endswith(".log"):
        runs = []
        for src in srcs:
            for line in open(src):
                if "MEASURE " in line:
                    runs.append(json.loads(line.split("MEASURE ", 1)[1]))
    else:
        runs = json.load(sys.stdin if srcs[0] == "-" else open(srcs[0]))
    for run in runs:
        if "name" not in run or "wall_ms" not in run:
            raise SystemExit(f"run without name/wall_ms: {run}")
    record = {
        "spike": spike,
        "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "lhl_rev": manifest_rev("LHL"),
        "lean_elpi_rev": manifest_rev("lean-elpi"),
        "machine": f"{platform.system()} {platform.machine()} {platform.processor()}".strip(),
        "runs": runs,
    }
    out = ROOT / "bench" / "results" / f"{spike}.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"spike": spike, "outcome": "ok", "evidence": str(out.relative_to(ROOT))}))


if __name__ == "__main__":
    main()
