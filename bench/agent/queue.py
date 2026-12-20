"""The LLM evaluation's queue: 61 positive Textbook benches × 4 arms, one attempt each, run one at a
time, at most `--daily` attempts a day (default 6), pausing when the CLI reports a usage limit.

`bench/results/M5-llm/queue.json` (committed) lists the attempts in order;
`bench/results/M5-llm/attempts.jsonl` holds one `lhl-attempt/1` line per finished attempt;
`bench/results/M5-llm/state.json` holds the pause and the day's count.  A restarted queue runs the
first queued attempt with no record; a recorded attempt is never rerun.  Attempts stopped by a
usage limit are recorded with stop `rate_limit`, verdict `error` (outside every denominator) and
put back at the end of the queue.

Started only through `bench/run_lhl_tasks.py llm`, which refuses unless an accepted decision
permits evaluating a model on LHL's tasks.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import sys

sys.path.append(str(pathlib.Path(__file__).resolve().parent))  # appended: `queue` must stay the stdlib module
from common import BUDGET, ROOT  # noqa: E402

DIR = ROOT / "bench" / "results" / "M5-llm"
ARMS = ("lh", "wp", "hoare", "vcgen")


def make_queue(benches: list[str]) -> list[str]:
    """Bench-major order, so a partial run covers all four arms of the benches it reached."""
    return [f"textbook/{arm}/{b}" for b in benches for arm in ARMS]


def load(path: pathlib.Path, default):
    return json.loads(path.read_text()) if path.exists() else default


def recorded(attempts: pathlib.Path) -> list[dict]:
    if not attempts.exists():
        return []
    return [json.loads(l) for l in attempts.read_text().splitlines() if l.strip()]


def next_ident(queue: list[str], records: list[dict]) -> str | None:
    """The first queued attempt without a final record; a `rate_limit` record does not count."""
    done = {f"{r['family']}/{r['arm']}/{r['task']}" for r in records if r.get("stop") != "rate_limit"}
    limited = [f"{r['family']}/{r['arm']}/{r['task']}" for r in records if r.get("stop") == "rate_limit"]
    for ident in queue:
        if ident not in done and ident not in limited:
            return ident
    for ident in limited:  # requeued at the end
        if ident not in done:
            return ident
    return None


def attempt_record(ident: str, run: dict, grade: dict | None, prompt: dict, provenance: dict,
                   checks_used: int) -> dict:
    family, arm, bench = ident.split("/")
    g = grade or {}
    error_stop = run["stop"] in ("rate_limit", "http_error")
    return {"schema": "lhl-attempt/1", "run_id": "m5-llm", "task": bench, "family": family, "arm": arm,
            "sample": 0, "attempt": 1, "retries": [], "adapter": "claude-code-headless",
            "model": provenance.get("model"), "wire": "claude-code-cli", "condition": f"refine@{BUDGET}",
            "verdict": "error" if error_stop else g.get("verdict", "fail"), "proved": g.get("proved"),
            "reason": g.get("reason"), "checks": g.get("checks"), "axioms": g.get("axioms"),
            "tokens": run["tokens"], "usage": run.get("usage"), "wall_s": run.get("wall_s"),
            "model_s": None, "lean_s": g.get("lean_s"), "grade_s": g.get("grade_s"), "overload_wait_s": 0.0,
            "checker_calls": checks_used, "checker_budget": BUDGET, "heartbeats": g.get("heartbeats"),
            "grade_reused": g.get("grade_reused"), "stop": run["stop"], "final_sha256": g.get("final_sha256"),
            "cache_key": g.get("cache_key"),
            "provenance": {**provenance, "prompt": prompt["version"], "prompt_sha256": prompt["sha256"]}}


# @tg: implements:: [[openspec:lh-bench#Throttled queue within Pro limits]]
def step(*, queue: list[str], attempts: pathlib.Path, state_path: pathlib.Path, now: dt.datetime,
         daily: int, run_attempt) -> str:
    """Run at most one attempt.  `run_attempt(ident) -> record`.  Returns what happened:
    `done`, `paused`, `daily-cap`, or the identifier attempted."""
    state = load(state_path, {})
    if state.get("pause_until") and now < dt.datetime.fromisoformat(state["pause_until"]):
        return "paused"
    day = now.date().isoformat()
    if state.get("day") != day:
        state = {"day": day, "count": 0}
    if state["count"] >= daily:
        return "daily-cap"
    ident = next_ident(queue, recorded(attempts))
    if ident is None:
        return "done"
    rec = run_attempt(ident)
    with attempts.open("a") as f:
        f.write(json.dumps(rec, sort_keys=True) + "\n")
    state["count"] += 1
    if rec.get("stop") == "rate_limit":
        state["pause_until"] = (now + dt.timedelta(hours=5)).isoformat()
    else:
        state.pop("pause_until", None)
    state_path.write_text(json.dumps(state))
    return ident


# @tg: implements:: [[openspec:lh-bench#Attempt records in LHL's schema]]
def real_attempt(ident: str) -> dict:  # pragma: no cover - needs the CLI and the Pro plan
    import adapter  # noqa: PLC0415
    import check  # noqa: PLC0415
    import prompts  # noqa: PLC0415
    import workspace  # noqa: PLC0415
    sys.path.insert(0, str(ROOT / "bench"))
    import run_lhl_tasks as R  # noqa: PLC0415
    folder = workspace.build(ident)
    files, examples = workspace.files_for(ident)
    arm = ident.split("/")[1]
    prompt = prompts.build(arm, workspace.task_of(ident).template_text(), files, examples)
    run = adapter.run(folder, prompt)
    state = json.loads(workspace.state_path(folder).read_text())
    if state.get("stop") == "checker_budget":
        run["stop"] = "checker_budget"
    grade = None
    if run["stop"] not in ("rate_limit", "http_error"):
        task = R.select(R.manifest(), "textbook", "hoare" if arm == "lh" else arm, ident.split("/")[2])[0]
        grade = R.grade_region(task, R.region_of((folder / "Task.lean").read_text()))
    prov = {**R.provenance(), "cli_version": adapter.cli_version(), "model": adapter.MODEL,
            "sandbox": "claude-code tool restrictions"}
    return attempt_record(ident, run, grade, prompt, prov, state["checks"])


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="run_lhl_tasks.py llm")
    ap.add_argument("--daily", type=int, default=6)
    ap.add_argument("--once", action="store_true", help="run at most one attempt")
    a = ap.parse_args(argv)
    DIR.mkdir(parents=True, exist_ok=True)
    qp = DIR / "queue.json"
    if not qp.exists():
        sys.path.insert(0, str(ROOT / "bench"))
        import run_lhl_tasks as R  # noqa: PLC0415
        qp.write_text(json.dumps(make_queue(R.positive_benches()), indent=1) + "\n")
    queue = json.loads(qp.read_text())
    while True:
        what = step(queue=queue, attempts=DIR / "attempts.jsonl", state_path=DIR / "state.json",
                    now=dt.datetime.now(), daily=a.daily, run_attempt=real_attempt)
        print(what, flush=True)
        if what in ("done", "paused", "daily-cap") or a.once:
            return 0
