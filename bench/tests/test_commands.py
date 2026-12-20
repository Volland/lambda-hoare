import json
import pathlib
import tempfile
import unittest

from _util import ROOT
import run_lhl_tasks as R


class Commands(unittest.TestCase):
    # @tg: verifies:: [[openspec:lh-bench#One command per evaluation part#No-LLM rerun is deterministic]]
    def test_nollm_rerun_is_deterministic(self):
        def fake_run(arms, benches, grade, jobs):
            rows = []
            for b in benches:
                ok = len(b) % 2 == 0
                res = {"export": {"ok": ok, "region": "theorem x : True := trivial" if ok else None,
                                  "rule": None if ok else "HoareP.whileDo", "entry": None, "wall_s": 1.0},
                       "grade": {"verdict": "pass", "axioms": [], "heartbeats": {"total": len(b)}} if ok else None}
                rows += [("hoare", b, res), ("lh", b, res)]
            return rows
        outs = []
        saved_run, saved_res = R.run_tasks, R.RESULTS
        R.run_tasks = fake_run
        try:
            for _ in range(2):
                with tempfile.TemporaryDirectory() as d:
                    R.RESULTS = pathlib.Path(d)
                    R.nollm(["lh", "hoare"], ["clamp", "arraySum", "fibIter"], 1)
                    outs.append(json.loads((pathlib.Path(d) / "M5-nollm.json").read_text()))
        finally:
            R.run_tasks, R.RESULTS = saved_run, saved_res
        solved = [{a: sorted(b for b, v in o["arms"][a].items() if v["solved"]) for a in o["arms"]} for o in outs]
        sizes = [{b: v["certificate_chars"] for b, v in o["arms"]["hoare"].items()} for o in outs]
        self.assertEqual(solved[0], solved[1])
        self.assertEqual(sizes[0], sizes[1])
        self.assertEqual(solved[0]["lh"], ["arraySum"])

    # @tg: verifies:: [[openspec:lh-bench#Scope statement in the README#README states the harness difference]]
    def test_readme_states_the_harness_difference(self):
        text = (ROOT / "README.md").read_text()
        sec = text[text.index("## Benchmarks"):]
        sec = sec[: sec.find("\n## ", 4)] if "\n## " in sec[4:] else sec
        self.assertIn("headless Claude Code", sec)
        self.assertIn("lhlrun", sec)
        self.assertIn("not comparable", sec)
        self.assertIn("61", sec)


if __name__ == "__main__":
    unittest.main()
