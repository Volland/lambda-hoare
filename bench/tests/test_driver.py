import unittest

from _util import StubGrader
import run_lhl_tasks as R

TEMPLATE = "import X\n\n-- !task @start\ntheorem a_ok : True := by\n  sorry\n-- !task @end\n\nend\n"


def task(arm="vcgen", bench="clamp"):
    return R.select(R.manifest(), "textbook", arm, bench)[0]


class Driver(unittest.TestCase):
    def test_splice_replaces_only_the_region(self):
        out = R.splice(TEMPLATE, "theorem a_ok : True := trivial")
        self.assertEqual(out, "import X\n\n-- !task @start\ntheorem a_ok : True := trivial\n-- !task @end\n\nend\n")

    # @tg: verifies:: [[openspec:lh-bench#Splicing and grading through LHL's grader#One task graded]]
    def test_one_task_graded(self):
        checks = {k: True for k in ("compiled", "theorem", "kernel", "statement", "axioms", "clean", "layer")}
        g = StubGrader(verdict="pass", proved="ok", checks=checks, axioms=["propext"])
        res = R.grade_region(task(), "theorem clamp_ok : True := trivial", grader=g)
        rec = R.record(task(), res)
        self.assertEqual(g.calls, 1)
        self.assertEqual(rec["verdict"], "pass")
        self.assertEqual(set(rec["checks"]), set(checks))
        self.assertEqual(rec["schema"], "lhl-attempt/1")

    # @tg: verifies:: [[openspec:lh-bench#Splicing and grading through LHL's grader#Marker in the region]]
    def test_marker_in_the_region(self):
        g = StubGrader(verdict="pass")
        res = R.grade_region(task(bench="absValA"), "theorem x : True := trivial\n-- !task @end\n", grader=g)
        self.assertEqual(g.calls, 0)
        self.assertEqual((res["verdict"], res["reason"]), ("fail", "markers"))

    # @tg: verifies:: [[openspec:lh-bench#Splicing and grading through LHL's grader#The grader wins over λHoare]]
    def test_the_grader_wins(self):
        g = StubGrader(verdict="cheat", proved=None, reason="layer")
        res = R.grade_region(task("wp", "reverseArr"), "theorem reverseArr_ok : True := trivial", grader=g)
        rec = R.record(task("wp", "reverseArr"), res, extra={"export": {"ok": True}})
        self.assertEqual((rec["verdict"], rec["reason"]), ("cheat", "layer"))

    # @tg: verifies:: [[openspec:lh-bench#Splicing and grading through LHL's grader#Graded proof axioms are recorded]]
    def test_graded_axioms_recorded(self):
        g = StubGrader(verdict="pass", proved="ok", axioms=["propext", "Quot.sound"])
        rec = R.record(task("hoare", "arrayMin"), R.grade_region(task("hoare", "arrayMin"), "x", grader=g))
        self.assertLessEqual(set(rec["axioms"]), {"propext", "Classical.choice", "Quot.sound"})


if __name__ == "__main__":
    unittest.main()
