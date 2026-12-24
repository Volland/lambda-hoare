## 1. Scaffold

- [x] 1.1 `paper/p1/` with `main.tex`, `preamble.tex`, `sections/`, `figures/`, `refs.bib`
- [x] 1.2 `build.sh` (XeLaTeX + BibTeX) and `scripts/results.py` with pending markers
- [x] 1.3 Five TikZ figures: architecture, refutation, unification, annotations, evaluation design
- [x] 1.4 Print checks: A4, embedded fonts, no overfull figure, no undefined reference
- [x] 1.5 `build.sh` exits non-zero on an undefined reference

## 1b. Revision after the editor review (2026-12-16)

- [x] 1b.1 Premise corrected: LHL's Hoare proofs already leave assertions as metavariables (LHL Fig. 9); "Lean's `apply` cannot" removed; Fig. 4 redrawn with shape-coded marks
- [x] 1b.2 "Only invariants and contracts" restated as an aim; lemma-needing tasks fail by design, counted by cause (factorial example)
- [x] 1b.3 Contributions stated against proof-producing VCGs and FPC; related work extended (Gordon, Homeier–Martin, Simpl, VST-Floyd, CFML, IPM, Diaframe, RefinedC, FPC, mvcgen, LLM invariant work)
- [x] 1b.4 `ite`/`whileDo` handled through LHL's `ite_bw` and `strengthen`; size risk on chains of conditionals stated (tree 2^n, DAG linear)
- [x] 1b.5 Evaluation: vcgen main baseline (with and without cuts); H1–H4 falsifiable; paired size test; chain n = 2…10; check unit, failure feedback and frozen prompts defined; threats extended; §5.5 lists the plan changes
- [x] 1b.6 Status box and tense match what is built (M0, M1); plan digest printed by `results.py`
- [x] 1b.7 Factual fixes: relative completeness, partial correctness, scope vs forbidden constants, 83 vs 84 tasks; Fig. 3 at text width, Fig. 5 overlap fixed; bibliography pages
- [ ] 1b.8 Human review of the revised hypotheses ([[decisions-proposed#P1 plan revised after the editor review]]); then fold the new measurements into M3 and M5
- [ ] 1b.9 Verify the bibliography: compared with Crossref on 2026-12-24 (one page range fixed); entries Crossref lacks (arXiv, books, theses, workshops, `leanmvcgen`) still need a check by hand
- [x] 1b.10 Publish the results-pending draft as a Zenodo preprint: DOI 10.5281/zenodo.25303799 (https://zenodo.org/records/25303799, CC BY 4.0, version `draft-2026-12-16`); results go in a new version of that record

## 2. Fill from results

- [x] 2.1 After M2: refutation keys (`refute.*`)
- [x] 2.2 Chain keys: `lh_hoare` on `chain n`, n = 2…6 (`bench/p1_measure.py`); the plan asked for n ≤ 10 and the exported script, see §6.1
- [x] 2.3 Benchmark keys from `P1.json`: H1 and H3 contradicted, H2 partly supported, H4 not tested
- [x] 2.4 RQ5 stated as not run ([[decisions#LHL's license limits P1 to the no-LLM evaluation]])
- [x] 2.5 Correct the plan's claim that no proof-layer result existed when it was fixed: M2 and M3 results were committed earlier the same day (§4, §6)
- [ ] 2.6 `lh_export` rejects `chain n`: its script does not re-elaborate (`change` step); fix in the export, not in the paper

## 3. Finish

- [x] 3.1 `build.sh --final` passes with no pending key
- [ ] 3.2 Owner reviews the finished text; every claim cites a theorem, test or result key (review pass)
- [x] 3.3 Remove the "Draft — results pending" running head (now "Draft — not peer reviewed")
- [ ] 3.4 Publish the new version on Zenodo, which also corrects the timing claim of `draft-2026-12-16`
