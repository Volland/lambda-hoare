"""One attempt through headless Claude Code (`claude -p --output-format json`), the same for every
arm: one fixed Sonnet model, the task folder as working directory, tools limited to reading and
writing in the folder and running `./check`, 900 s wall and 120 turns.  Tokens come from the
CLI's `usage` object, mapped as LHL maps the `/v1/messages` wire (`docs/PROTOCOL.md` §5)."""
from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import time

sys.path.append(str(pathlib.Path(__file__).resolve().parent))  # appended: `queue` must stay the stdlib module
from common import MAX_TURNS, WALL_S  # noqa: E402

MODEL = "claude-sonnet-5-5"
ADAPTER = "claude-code-headless"
ALLOWED = "Read Write Edit Bash(./check)"
DISALLOWED = "WebFetch WebSearch Agent Task NotebookEdit"
USAGE_LIMIT_MARKERS = ("usage limit", "rate limit", "limit reached")


def claude_bin() -> str:
    return os.environ.get("LH_CLAUDE", "claude")


# @tg: implements:: [[openspec:lh-bench#Headless Claude Code adapter]]
def command(prompt: dict, model: str = MODEL) -> list[str]:
    """The CLI call: the same for every arm, apart from the prompt."""
    return [claude_bin(), "-p", prompt["user"], "--output-format", "json", "--model", model,
            "--append-system-prompt", prompt["system"], "--max-turns", str(MAX_TURNS),
            "--allowedTools", ALLOWED, "--disallowedTools", DISALLOWED,
            "--permission-mode", "dontAsk"]


# @tg: implements:: [[openspec:lh-bench#Token accounting from the CLI]]
def tokens(usage: dict | None) -> dict:
    """LHL's token fields from the CLI's `usage`: all null when it is missing."""
    if not usage:
        return {"in": None, "out": None, "cached_in": None, "reasoning": None}
    cr = usage.get("cache_read_input_tokens", 0) or 0
    cc = usage.get("cache_creation_input_tokens", 0) or 0
    return {"in": (usage.get("input_tokens", 0) or 0) + cr + cc, "out": usage.get("output_tokens", 0) or 0,
            "cached_in": cr, "reasoning": None}


def cli_version() -> str | None:
    try:
        return subprocess.run([claude_bin(), "--version"], capture_output=True, text=True, timeout=30).stdout.strip()
    except (OSError, subprocess.TimeoutExpired):
        return None


def run(folder: pathlib.Path, prompt: dict, model: str = MODEL, wall_s: int = WALL_S) -> dict:
    """Run one attempt: `stop`, `tokens`, the raw `usage`, wall time and the CLI's result."""
    t0 = time.time()
    try:
        p = subprocess.run(command(prompt, model), cwd=folder, capture_output=True, text=True, timeout=wall_s)
        out, code = p.stdout, p.returncode
    except subprocess.TimeoutExpired as e:
        out, code = (e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or ""), -1
        return {"stop": "timeout", "tokens": tokens(None), "usage": None, "wall_s": round(time.time() - t0, 1),
                "result": None, "exit": code}
    wall = round(time.time() - t0, 1)
    try:
        res = json.loads(out)
    except json.JSONDecodeError:
        res = None
    if not isinstance(res, dict):
        text = out.lower()
        stop = "rate_limit" if any(m in text for m in USAGE_LIMIT_MARKERS) else "http_error"
        return {"stop": stop, "tokens": tokens(None), "usage": None, "wall_s": wall, "result": None, "exit": code}
    usage = res.get("usage")
    msg = str(res.get("result", "")).lower()
    if res.get("is_error") and any(m in msg for m in USAGE_LIMIT_MARKERS):
        stop = "rate_limit"
    elif res.get("subtype") == "error_max_turns":
        stop = "max_turns"
    elif res.get("is_error"):
        stop = "http_error"
    else:
        stop = "submitted"
    return {"stop": stop, "tokens": tokens(usage), "usage": usage, "wall_s": wall,
            "turns": res.get("num_turns"), "result": res.get("result"), "exit": code}
