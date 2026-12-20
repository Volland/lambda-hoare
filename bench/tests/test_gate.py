import pathlib
import tempfile
import unittest

from _util import ROOT  # noqa: F401
import run_lhl_tasks as R

DECISION = """## LHL's license limits P1 to the no-LLM evaluation

Lead.

Status: {status}, 2026-12-16. `llm_evaluation: {value}`.
"""


class Gate(unittest.TestCase):
    def gate(self, text):
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "decisions.md"
            p.write_text(text)
            return R.llm_gate(p)

    # @tg: verifies:: [[openspec:lh-bench#LLM evaluation is gated on a license decision#No decision, no LLM run]]
    def test_no_decision_no_llm_run(self):
        ok, msg = self.gate("# Decisions\n\n## Something else\n\nStatus: accepted.\n")
        self.assertFalse(ok)
        self.assertEqual(msg, "llm evaluation blocked: no accepted decision on LHL license terms (HANDOVER §11)")
        ok, _ = self.gate(DECISION.format(status="proposed", value="permitted"))
        self.assertFalse(ok)
        ok, msg = self.gate(DECISION.format(status="accepted", value="not-permitted"))
        self.assertFalse(ok)
        self.assertIn("not-permitted", msg)
        ok, _ = self.gate(DECISION.format(status="accepted", value="permitted"))
        self.assertTrue(ok)

    def test_llm_part_exits_2_with_the_repository_decision(self):
        self.assertFalse(R.llm_gate()[0])
        self.assertEqual(R.main(["llm"]), 2)

    # @tg: verifies:: [[openspec:lh-bench#LLM evaluation is gated on a license decision#No-LLM part runs regardless]]
    def test_nollm_part_runs_regardless(self):
        calls = []
        orig = R.run_tasks
        R.run_tasks = lambda arms, benches, grade, jobs: calls.append((arms, benches)) or []
        try:
            with tempfile.TemporaryDirectory() as d:
                saved = R.RESULTS
                R.RESULTS = pathlib.Path(d)
                try:
                    self.assertEqual(R.nollm(["hoare"], ["clamp"], 1), 0)
                finally:
                    R.RESULTS = saved
        finally:
            R.run_tasks = orig
        self.assertEqual(calls, [(["hoare"], ["clamp"])])


if __name__ == "__main__":
    unittest.main()
