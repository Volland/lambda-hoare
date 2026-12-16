import json
import pathlib
import subprocess
import unittest

from _util import ROOT
import extract_certs as X
import run_lhl_tasks as R

RESULTS = ROOT / "bench" / "results" / "M5-nollm.json"


class NoLlm(unittest.TestCase):
    # @tg: verifies:: [[openspec:lh-bench#Deterministic evaluation without an LLM#Certificate extracted from a VCGen reference]]
    def test_certificate_extracted_from_a_vcgen_reference(self):
        src, info = X.extract("arraySum", {t["bench"]: t for t in R.manifest() if t["family"] == "textbook"})
        ref = (X.REFS / "vcgen" / "arraySum.lean").read_text()
        inv = ref[ref.index("def arraySum_inv"):].split("\n\n")[0]
        self.assertIn(inv, src)
        self.assertIn("invs := [arraySum_inv]", src)
        self.assertEqual(src, (ROOT / "certs" / "textbook" / "arraySum.lean").read_text())
        _, h = X.extract("heapSort", {t["bench"]: t for t in R.manifest() if t["family"] == "textbook"})
        self.assertEqual(h["cuts_dropped"], 4)
        self.assertNotIn("cut", X.extract("heapSort", {t["bench"]: t for t in R.manifest()
                                                     if t["family"] == "textbook"})[0].split("def cert")[1])

    # @tg: verifies:: [[openspec:lh-bench#Deterministic evaluation without an LLM#Unsolved task is reported, not hidden]]
    def test_unsolved_task_is_reported(self):
        r = json.loads(RESULTS.read_text())
        self.assertEqual(r["denominator"], 61)
        for arm in ("lh", "wp", "hoare", "vcgen"):
            self.assertEqual(len(r["arms"][arm]), 61, arm)
        hs = r["arms"]["lh"]["heapSort"]
        if not hs["solved"]:
            self.assertTrue(hs["rule"] or hs["verdict"], "an unsolved task names its failing rule or verdict")
        none = [b for b, v in r["arms"]["lh"].items() if v["certificate_source"] == "none"]
        self.assertTrue(all(not r["arms"]["lh"][b]["solved"] for b in none))

    # @tg: verifies:: [[openspec:lh-bench#Deterministic evaluation without an LLM#No-LLM passes are axiom-clean]]
    def test_nollm_passes_are_axiom_clean(self):
        r = json.loads(RESULTS.read_text())
        lines = [json.loads(l) for l in (ROOT / "bench" / "results" / "M5-nollm" / "attempts.jsonl").read_text().splitlines()]
        passes = [l for l in lines if l["verdict"] == "pass"]
        self.assertTrue(passes)
        for l in passes:
            self.assertTrue(l["checks"]["axioms"], l["task"])
            self.assertLessEqual(set(l["axioms"]), {"propext", "Classical.choice", "Quot.sound"}, l["task"])
            self.assertTrue(r["arms"][l["arm"]][l["task"]]["solved"])

    # @tg: verifies:: [[openspec:lh-bench#Intermediate assertion inference measure#All seq assertions inferred for factorial]]
    def test_all_seq_assertions_inferred_for_factorial(self):
        u = json.loads((ROOT / "bench" / "results" / "M5-unif.json").read_text())
        self.assertIn("factorial", u["benches"])
        f = u["benches"]["factorial"]
        self.assertGreater(f["seq"], 0)
        self.assertEqual(f["candidate"], 0)
        self.assertEqual(f["unified"], f["seq"])

    # @tg: verifies:: [[openspec:lh-bench#Intermediate assertion inference measure#Certificate with a cut rejected]]
    def test_certificate_with_a_cut_rejected(self):
        src = ROOT / ".lake" / "m5" / "tests" / "CutCert.lean"
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text("""import LHL.Hoare.HoareHelpers
import LHL.Bench.Textbook.Max3A
import LambdaHoare
open LHL LHL.Vcgen LHL.Bench.Textbook

namespace max3A
def cert : Annots := [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [], cuts := [some (fun _ _ => True)] })]
end max3A

theorem t : LHL.Hoare.ProgramProvable Max3A.spec Max3A.program := by
  lh_hoare cert:=max3A.cert
""")
        p = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, capture_output=True, text=True, timeout=600)
        out = p.stdout + p.stderr
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("max3A.cert.main.cuts[0]", out)
        self.assertIn("no intermediate assertion", out)


if __name__ == "__main__":
    unittest.main()
