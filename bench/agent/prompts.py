"""The system prompt, built as `runner/lhlrun/prompts.py` builds it: LHL's shared rules, the arm's
block (`docs/arms/<arm>.md` for LHL's arms, `bench/agent/prompt/lh.md` for `lh`) and the mode
block with `k = 25`, with one line saying that `check` is the folder's `./check`.  The SHA-256 of
the system prompt is the prompt version recorded with every attempt."""
from __future__ import annotations

import hashlib
import pathlib

from common import BUDGET, lhlrun

HERE = pathlib.Path(__file__).resolve().parent
CHECK_LINE = "`check` is the command `./check` in this directory; run it with the `Bash` tool."


def system_prompt(arm: str) -> str:
    lr = lhlrun()
    P = lr.prompts
    arms_dir = HERE / "prompt" if arm == "lh" else None
    block = P.arm_block(arm, arms_dir)
    return f"{P.SHARED}\n\n{block.text}\n\n{P.mode_block('harness', BUDGET, bash=False)}\n{CHECK_LINE}\n"


def build(arm: str, template: str, files: dict[str, str], examples: dict[str, str]) -> dict:
    lr = lhlrun()
    system = system_prompt(arm)
    user = lr.prompts.user_message(template, files, inline=False, examples=examples)
    if arm == "lh":
        user += "\nWrite your certificate in `Cert.lean`; `Task.lean` is the hoare arm's task it is graded in.\n"
    sha = hashlib.sha256(system.encode()).hexdigest()
    return {"system": system, "user": user, "sha256": sha, "version": f"{arm}/harness@k{BUDGET}:{sha[:12]}"}
