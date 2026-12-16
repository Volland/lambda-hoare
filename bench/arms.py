#!/usr/bin/env python3
"""LHL's arms: each arm's scope module, the import closure of its scope (the modules a proof in
that arm may use) and its `proof_forbidden_constants`, read from `arms/<arm>.json` at the pin.

    python3 -I bench/arms.py [arm]     # prints the closure size and forbidden count per arm
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL = ROOT / ".lake" / "packages" / "LHL"
IMPORT = re.compile(r"^import\s+(\S+)", re.M)


def arm(name: str) -> dict:
    return json.loads((LHL / "arms" / f"{name}.json").read_text())


def closure(module: str) -> list[str]:
    """The LHL modules `module` imports, transitively (itself included)."""
    seen: set[str] = set()
    todo = [module]
    while todo:
        m = todo.pop()
        if m in seen or not m.startswith("LHL"):
            continue
        p = LHL / (m.replace(".", "/") + ".lean")
        if not p.exists():
            continue
        seen.add(m)
        todo.extend(IMPORT.findall(p.read_text()))
    return sorted(seen)


def summary(name: str) -> dict:
    a = arm(name)
    return {"arm": name, "scope": a["scope"], "closure": closure(a["scope"]),
            "forbidden": a.get("proof_forbidden_constants", [])}


def main(argv: list[str]) -> int:
    names = argv or sorted(p.stem for p in (LHL / "arms").glob("*.json"))
    for n in names:
        s = summary(n)
        print(f"{n:10} scope {s['scope']:24} closure {len(s['closure']):3} modules, "
              f"{len(s['forbidden']):4} forbidden constants")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
