"""Paths and LHL's runner modules, shared by the adapter's parts."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
LHL = ROOT / ".lake" / "packages" / "LHL"
STATE = ROOT / ".lake" / "m5" / "agent"
BUDGET = 25
WALL_S = 900
MAX_TURNS = 120


def lhlrun():
    """LHL's runner package (`runner/lhlrun`), unchanged, at the pin."""
    p = str(LHL / "runner")
    if p not in sys.path:
        sys.path.insert(0, p)
    import lhlrun.prompts  # noqa: PLC0415,F401
    import lhlrun.tasks  # noqa: PLC0415,F401
    import lhlrun  # noqa: PLC0415
    return lhlrun
