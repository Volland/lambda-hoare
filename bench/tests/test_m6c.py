"""M6c: the search baseline in bench/results/M6c.json."""

import json
import pathlib
import unittest

RESULTS = pathlib.Path(__file__).resolve().parents[1] / "results" / "M6c.json"


class Baseline(unittest.TestCase):
    # @tg: verifies:: [[openspec:lh-conc#Measured interleaving search#Baseline recorded]]
    def test_baseline_recorded(self):
        d = json.loads(RESULTS.read_text())
        prof = d["profile_ms_per_configuration"]
        for phase in ("cstep", "live_canon", "key_to_string", "visited_map"):
            self.assertIn(phase, prof["before"])
            self.assertIn(phase, prof["after_while_tt_memo"])
        self.assertLess(prof["after_while_tt_memo"]["live_canon"], prof["before"]["live_canon"])
        s = d["search_from_known_entry"]
        self.assertEqual(s["program"], "gcNoShade")
        self.assertFalse(s["found"])
        self.assertEqual([b["k"] for b in s["per_bound"]], [0, 1, 2])
        self.assertIn("bounded", d["note"])


if __name__ == "__main__":
    unittest.main()
