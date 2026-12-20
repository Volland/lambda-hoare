"""The LLM adapter, with a stand-in `claude` script: no model runs, no Pro quota is spent."""
import datetime as dt
import json
import os
import pathlib
import stat
import tempfile
import unittest

from _util import StubGrader
import adapter
import check
import prompts
import workspace
from agent import queue as Q

FAKE = """#!/bin/sh
# the stand-in `claude`: prints the JSON the CLI prints, from $FAKE_CLAUDE_OUT, and logs its argv
printf '%s\\n' "$@" > "$FAKE_CLAUDE_ARGV"
cat "$FAKE_CLAUDE_OUT"
"""


class Fake:
    def __init__(self, result):
        self.dir = tempfile.TemporaryDirectory()
        d = pathlib.Path(self.dir.name)
        self.bin = d / "claude"
        self.bin.write_text(FAKE)
        self.bin.chmod(self.bin.stat().st_mode | stat.S_IXUSR)
        self.out = d / "out.json"
        self.out.write_text(result if isinstance(result, str) else json.dumps(result))
        self.argv = d / "argv"
        os.environ.update(LH_CLAUDE=str(self.bin), FAKE_CLAUDE_OUT=str(self.out), FAKE_CLAUDE_ARGV=str(self.argv))

    def args(self):
        return self.argv.read_text().split("\n")

    def close(self):
        self.dir.cleanup()


PROMPT = {"system": "S", "user": "U", "sha256": "0" * 64, "version": "x"}


class Agent(unittest.TestCase):
    # @tg: verifies:: [[openspec:lh-bench#Headless Claude Code adapter#Tools outside the folder refused]]
    def test_tools_outside_the_folder_refused(self):
        cmd = adapter.command(PROMPT)
        allowed = cmd[cmd.index("--allowedTools") + 1].split()
        self.assertEqual(allowed, ["Read", "Write", "Edit", "Bash(./check)"])
        for t in ("WebFetch", "WebSearch", "Agent"):
            self.assertIn(t, cmd[cmd.index("--disallowedTools") + 1].split())
        self.assertEqual(cmd[cmd.index("--permission-mode") + 1], "dontAsk")
        with tempfile.TemporaryDirectory() as parent:
            folder = workspace.build("textbook/wp/binarySearchA", pathlib.Path(parent))
            self.assertTrue((folder / "Task.lean").exists())
            self.assertTrue(os.access(folder / "check", os.X_OK))
            self.assertFalse((folder / "refs").exists(), "no reference proof in the folder")
            self.assertFalse(workspace.state_path(folder).is_relative_to(folder))

    # @tg: verifies:: [[openspec:lh-bench#Headless Claude Code adapter#Same adapter for every arm]]
    def test_same_adapter_for_every_arm(self):
        ps = {a: prompts.system_prompt(a) for a in ("lh", "wp", "hoare", "vcgen")}
        cmds = {a: adapter.command({**PROMPT, "system": ps[a]}) for a in ps}
        strip = lambda c: [x for i, x in enumerate(c) if c[i - 1] != "--append-system-prompt"]  # noqa: E731
        self.assertEqual(len({tuple(strip(c)) for c in cmds.values()}), 1)
        shared = ps["wp"].split("\n\n")[0]
        for a, s in ps.items():
            self.assertTrue(s.startswith(shared), a)
            self.assertIn("You have 25 checks", s, a)
        self.assertEqual(len(set(ps.values())), 4)

    # @tg: verifies:: [[openspec:lh-bench#Token accounting from the CLI#Tokens read from the CLI]]
    def test_tokens_read_from_the_cli(self):
        usage = {"input_tokens": 1200, "cache_read_input_tokens": 30000, "cache_creation_input_tokens": 5000,
                 "output_tokens": 4000}
        fake = Fake({"type": "result", "subtype": "success", "is_error": False, "result": "done",
                     "num_turns": 7, "usage": usage})
        try:
            with tempfile.TemporaryDirectory() as d:
                run = adapter.run(pathlib.Path(d), PROMPT)
        finally:
            fake.close()
        self.assertEqual(run["tokens"], {"in": 36200, "out": 4000, "cached_in": 30000, "reasoning": None})
        self.assertEqual(run["usage"], usage)
        self.assertEqual(run["stop"], "submitted")

    # @tg: verifies:: [[openspec:lh-bench#Token accounting from the CLI#Usage missing from the result]]
    def test_usage_missing_from_the_result(self):
        fake = Fake("Error: something went wrong\n")
        try:
            with tempfile.TemporaryDirectory() as d:
                run = adapter.run(pathlib.Path(d), PROMPT)
        finally:
            fake.close()
        self.assertEqual(run["tokens"], {"in": None, "out": None, "cached_in": None, "reasoning": None})
        rec = Q.attempt_record("textbook/vcgen/fibIter", run, None, PROMPT, {}, 0)
        self.assertEqual(rec["verdict"], "error")
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "a.jsonl").write_text(json.dumps({**rec, "stop": "rate_limit"}) + "\n")
            self.assertEqual(Q.next_ident(["textbook/vcgen/fibIter", "textbook/lh/x"], Q.recorded(d / "a.jsonl")),
                             "textbook/lh/x")

    # @tg: verifies:: [[openspec:lh-bench#Check command with a fixed budget#Twenty-sixth check refused]]
    def test_twenty_sixth_check_refused(self):
        with tempfile.TemporaryDirectory() as parent:
            folder = workspace.build("textbook/vcgen/gcdSub", pathlib.Path(parent))
            workspace.state_path(folder).write_text(json.dumps({"ident": "textbook/vcgen/gcdSub", "checks": 25}))
            g = StubGrader(verdict="pass")
            text, summary = check.check("textbook/vcgen/gcdSub", folder, grader=g,
                                        lean=lambda p: self.fail("Lean must not run"))
            self.assertEqual(g.calls, 0)
            self.assertIn("budget of 25 checks is spent", text)
            self.assertEqual(summary["stop"], "checker_budget")

    # @tg: verifies:: [[openspec:lh-bench#Check command with a fixed budget#No certificate candidate works]]
    def test_no_certificate_candidate_works(self):
        lean_error = ("Cert.lean:9:2: error: lh_hoare: failed\n  rule:     HoareP.whileDo — Hoare/Hoare.lean:L133, "
                      "premise inductive\n  entry:    LambdaHoare.Agent.candidates[2]\n  tried:    candidates 0, 1, 2\n"
                      "  doc:      docs/proof-layer.md#loop-invariants\n")
        with tempfile.TemporaryDirectory() as parent:
            folder = workspace.build("textbook/lh/collatz", pathlib.Path(parent))
            self.assertIn("def cert : Annots", (folder / "Cert.lean").read_text())
            (folder / "Cert.lean").write_text((folder / "Cert.lean").read_text().replace(
                "/-- The certificate", "def candidates : List Inv := [fun _ _ => True, fun _ _ => True, fun _ _ => True]\n\n/-- The certificate"))
            text, summary = check.check("textbook/lh/collatz", folder, grader=StubGrader(verdict="pass"),
                                        lean=lambda p: (1, lean_error))
            src = (check.ROOT / ".lake" / "m5" / "agent" / "lean" / f"{folder.name}.lean").read_text()
        self.assertIn("candidates:=LambdaHoare.Agent.candidates", src)
        self.assertIn("HoareP.whileDo", text)
        self.assertIn("candidates 0, 1, 2", text)
        self.assertIn("docs/proof-layer.md", text)
        self.assertIn("certificate was not accepted", text)
        self.assertNotIn("incorrect", text.split("This says")[0])
        self.assertEqual(summary["verdict"], "fail")

    # @tg: verifies:: [[openspec:lh-bench#Throttled queue within Pro limits#Usage limit hit]]
    def test_usage_limit_hit(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            queue = ["textbook/hoare/kadaneA", "textbook/wp/kadaneA"]
            now = dt.datetime(2026, 12, 16, 10, 0)
            limited = lambda ident: {"family": "textbook", "arm": ident.split("/")[1], "task": "kadaneA",  # noqa: E731
                                     "stop": "rate_limit", "verdict": "error"}
            self.assertEqual(Q.step(queue=queue, attempts=d / "a.jsonl", state_path=d / "s.json", now=now,
                                    daily=6, run_attempt=limited), "textbook/hoare/kadaneA")
            ran = []
            self.assertEqual(Q.step(queue=queue, attempts=d / "a.jsonl", state_path=d / "s.json",
                                    now=now + dt.timedelta(hours=1), daily=6, run_attempt=ran.append), "paused")
            self.assertEqual(ran, [])
            later = now + dt.timedelta(hours=6)
            ok = lambda ident: {"family": "textbook", "arm": ident.split("/")[1], "task": "kadaneA",  # noqa: E731
                                "stop": "submitted", "verdict": "pass"}
            self.assertEqual(Q.step(queue=queue, attempts=d / "a.jsonl", state_path=d / "s.json", now=later,
                                    daily=6, run_attempt=ok), "textbook/wp/kadaneA")
            self.assertEqual(Q.step(queue=queue, attempts=d / "a.jsonl", state_path=d / "s.json", now=later,
                                    daily=6, run_attempt=ok), "textbook/hoare/kadaneA", "requeued at the end")

    # @tg: verifies:: [[openspec:lh-bench#Throttled queue within Pro limits#Resume after a crash]]
    def test_resume_after_a_crash(self):
        queue = Q.make_queue([f"b{i:02}" for i in range(15)])
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            rec = lambda ident: {"family": "textbook", "arm": ident.split("/")[1], "task": ident.split("/")[2],  # noqa: E731
                                 "stop": "submitted", "verdict": "fail"}
            day = dt.datetime(2026, 12, 16)
            for i in range(40):
                Q.step(queue=queue, attempts=d / "a.jsonl", state_path=d / "s.json",
                       now=day + dt.timedelta(days=i), daily=1, run_attempt=rec)
            # killed here; a new process reads the same files
            seen = []
            Q.step(queue=queue, attempts=d / "a.jsonl", state_path=d / "s.json", now=day + dt.timedelta(days=41),
                   daily=1, run_attempt=lambda ident: seen.append(ident) or rec(ident))
            self.assertEqual(seen, [queue[40]])
            lines = (d / "a.jsonl").read_text().splitlines()
            self.assertEqual(len(lines), 41)
            self.assertEqual([json.loads(l)["task"] for l in lines[:40]], [q.split("/")[2] for q in queue[:40]])

    # @tg: verifies:: [[openspec:lh-bench#Attempt records in LHL's schema#Record of a passing attempt]]
    def test_record_of_a_passing_attempt(self):
        run = {"stop": "submitted", "tokens": adapter.tokens({"input_tokens": 1, "output_tokens": 2}),
               "usage": {"input_tokens": 1, "output_tokens": 2}, "wall_s": 3.0}
        import run_lhl_tasks as R
        rec = Q.attempt_record("textbook/lh/linearSearch", run, {"verdict": "pass", "proved": "ok"}, PROMPT,
                               {**R.provenance(), "model": adapter.MODEL, "cli_version": "x"}, 4)
        self.assertEqual((rec["arm"], rec["family"], rec["task"], rec["verdict"], rec["proved"]),
                         ("lh", "textbook", "linearSearch", "pass", "ok"))
        self.assertEqual(rec["provenance"]["library_sha"], "1cd8c69c00f9295cbe2bd82861cafbd2684ea480")
        self.assertEqual(rec["adapter"], "claude-code-headless")
        self.assertEqual(rec["usage"], run["usage"])
        self.assertEqual(rec["checker_budget"], 25)


if __name__ == "__main__":
    unittest.main()
