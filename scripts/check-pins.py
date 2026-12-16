#!/usr/bin/env python3
"""Checks the pins of lake-manifest.json against the plan. Standard library only."""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL_REV = "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"


# @tg: verifies:: [[openspec:lh-workspace#Pinned workspace build#Incompatible toolchains are recorded, not patched]]
def check_lhl_unpatched() -> None:
    """No file of LHL is modified to make the build pass: its checkout is clean at the pin."""
    import subprocess
    lhl = ROOT / ".lake" / "packages" / "LHL"
    if not lhl.exists():
        return  # not fetched yet (`lake update`); nothing can be patched
    head = subprocess.run(["git", "-C", str(lhl), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", str(lhl), "status", "--porcelain", "--untracked-files=no"], capture_output=True, text=True).stdout
    assert head == LHL_REV, f"LHL checkout at {head}"
    assert not dirty.strip(), f"LHL checkout is modified:\n{dirty}"


# @tg: verifies:: [[openspec:lh-workspace#Pinned workspace build#Revisions are pinned]]
def main() -> int:
    pkgs = {p["name"].strip("«»"): p for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    assert pkgs["LHL"]["rev"] == LHL_REV, f"LHL rev {pkgs['LHL']['rev']}"
    elpi = pkgs["lean-elpi"]
    assert elpi["inputRev"] == "v0.4.6", f"lean-elpi inputRev {elpi['inputRev']}"
    decisions = (ROOT / "tg.md" / "decisions.md").read_text()
    m = re.search(r"lean-elpi `v0\.4\.6` is commit `([0-9a-f]{40})`", decisions)
    assert m, "tg.md/decisions.md does not record the commit of lean-elpi v0.4.6"
    assert elpi["rev"] == m.group(1), f"lean-elpi rev {elpi['rev']} != recorded {m.group(1)} (moved tag?)"
    assert not any("mathlib" in n.lower() for n in pkgs), "mathlib must not be a dependency"
    check_lhl_unpatched()
    print("pins ok: LHL", LHL_REV[:7], "lean-elpi v0.4.6", elpi["rev"][:7], "no mathlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
