"""conc-rg (M6b): the recorded grades of the two benchmark proofs, and the grader's word over
λHoare's when they disagree.  `bench/results/M6b.json` is written by
`python3 -I bench/run_lhl_tasks.py conc`, which proves, exports and grades with LHL's grader."""
import json
import unittest

from _util import ROOT, StubGrader
import run_lhl_tasks as R

RESULTS = ROOT / "bench" / "results" / "M6b.json"
ALL_CHECKS = {"compiled", "theorem", "kernel", "statement", "axioms", "clean", "layer", "comparator"}


class ConcGrade(unittest.TestCase):
    def setUp(self):
        self.r = json.loads(RESULTS.read_text())["benches"]

    def graded_pass(self, bench):
        row = self.r[bench]
        self.assertEqual(row["verdict"], "pass")
        self.assertTrue(row["solved"])
        self.assertEqual({k for k, v in row["checks"].items() if v}, ALL_CHECKS)
        self.assertEqual(row["axioms"], ["propext", "Classical.choice", "Quot.sound"])

    # @tg: verifies:: [[openspec:lh-conc#Concurrent benchmark proofs#parallelQuickSort graded in conc-rg]]
    def test_parallel_quicksort_graded_in_conc_rg(self):
        self.graded_pass("parallelQuickSort")
        src = R.conc_driver_source({"bench": "parallelQuickSort",
                                    "template": "tasks/blogpost/conc-rg/parallelQuickSort.lean"},
                                   R.ROOT / "out.lean")
        self.assertIn("lh_rg_export", src)
        self.assertIn("(cert := LambdaHoare.Cert.Conc.parallelQuickSort.rg)", src)

    # @tg: verifies:: [[openspec:lh-conc#Concurrent benchmark proofs#gcCoarse graded in conc-rg]]
    def test_gc_coarse_graded_in_conc_rg(self):
        self.graded_pass("gcCoarse")
        row = self.r["gcCoarse"]
        # the certificate's size, against Meta's reference
        self.assertGreater(row["reference_lines"], 0)
        self.assertGreater(row["certificate_lines"], 0)

    # @tg: verifies:: [[openspec:lh-conc#Concurrent benchmark proofs#Exported conc-rg regions are axiom-clean]]
    def test_exported_regions_are_axiom_clean(self):
        # the axioms LHL's grader reports for `parallelQuickSort_ok` and `gcCoarse_ok`, each
        # elaborated under its template's header (the export's round trip checks them too)
        for bench in ("parallelQuickSort", "gcCoarse"):
            self.assertEqual(self.r[bench]["axioms"], ["propext", "Classical.choice", "Quot.sound"], bench)

    # @tg: verifies:: [[openspec:lh-conc#Concurrent benchmark proofs#Checker wins over λHoare]]
    def test_checker_wins_over_lambda_hoare(self):
        # a region that elaborated in λHoare's environment, which the grader rejects for its layer
        region = "theorem parallelQuickSort_ok : True := by\n  exact LHL.Conc.RG.SafeN\n"
        stub = StubGrader(verdict="cheat", reason="layer", checks={"layer": False}, axioms=None)
        code = R.conc(["parallelQuickSort"], grader=stub,
                      export=lambda task: {"ok": True, "region": region, "wall_s": 0.0})
        self.assertEqual(stub.calls, 1)
        self.assertEqual(code, 1, "a cheat/layer verdict counts as unsolved")


if __name__ == "__main__":
    unittest.main()
