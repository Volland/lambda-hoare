"""LHL's grader, run unchanged from the pinned clone (decision "Grading runs LHL's grader unchanged").

`grader()` is `lhlrun.grade.Grader` (`runner/lhlrun/grade.py`) over the installation in
`.lake/packages/LHL`: `lhl-elab` and `lhl-check` built there by `bench/setup_grader.sh`, comparator
in `.lake/comparator`, verdicts cached in `.lake/m5/cache`.  Only the sandbox differs: `bwrap` is
Linux-only, so the no-LLM evaluation, which grades λHoare's own exports, runs the executables
unconfined (`Sandbox.unconfined_for_tests`).  An agent's output is graded in the container
(`bench/container.sh`) instead.

Standard library only, plus LHL's runner package from the pinned clone.
"""
from __future__ import annotations

import os
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LHL = ROOT / ".lake" / "packages" / "LHL"
COMPARATOR = ROOT / ".lake" / "comparator"
CACHE = ROOT / ".lake" / "m5" / "cache"
LHL_SHA = "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"

sys.path.insert(0, str(LHL / "runner"))

from lhlrun.config import Config  # noqa: E402
from lhlrun.grade import Grader  # noqa: E402
from lhlrun.sandbox import Sandbox  # noqa: E402
from lhlrun.tasks import SpliceError, Task, extract_region, load_manifest, load_task, splice  # noqa: E402,F401


def config() -> Config:
    env = dict(os.environ)
    env.update({
        "LHL_ROOT": str(LHL),
        "LHL_COMPARATOR": str(COMPARATOR),
        "LHL_CACHE_DIR": str(CACHE),
        "LHL_MEMORY_CAP": "none",
        "LHL_LIBRARY_SHA": LHL_SHA,
        "LHL_CHECK_TIMEOUT_S": env.get("LH_CHECK_TIMEOUT_S", "600"),
    })
    return Config.from_env(env)


def grader() -> Grader:
    return Grader(config(), sandbox=Sandbox.unconfined_for_tests())


def task(ident: str) -> Task:
    """`ident` is `family/arm/bench`, as in `tasks/manifest.jsonl`."""
    return load_task(LHL, ident)
