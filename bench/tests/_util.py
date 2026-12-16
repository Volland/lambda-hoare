"""Shared test helpers: the bench folder on `sys.path`, and stub graders."""
from __future__ import annotations

import pathlib
import sys

BENCH = pathlib.Path(__file__).resolve().parents[1]
ROOT = BENCH.parent
for p in (str(BENCH), str(BENCH / "agent")):
    if p not in sys.path:
        sys.path.append(p)


class StubResult:
    def __init__(self, **kw):
        self.kw = kw
        self.verdict = kw.get("verdict")

    def to_json(self):
        return dict(self.kw)

    def feedback(self, *a, **k):
        return f"verdict: {self.verdict}"


class StubGrader:
    """Returns a fixed grade; counts its calls."""

    def __init__(self, **kw):
        self.kw = kw
        self.calls = 0

    def final(self, task, text):
        self.calls += 1
        self.last_text = text
        return StubResult(**self.kw)

    check = final
