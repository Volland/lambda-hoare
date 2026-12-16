## 1. Scaffold

- [x] 1.1 `paper/p1/` with `main.tex`, `preamble.tex`, `sections/`, `figures/`, `refs.bib`
- [x] 1.2 `build.sh` (XeLaTeX + BibTeX) and `scripts/results.py` with pending markers
- [x] 1.3 Five TikZ figures: architecture, refutation, unification, annotations, evaluation design
- [x] 1.4 Print checks: A4, embedded fonts, no overfull figure, no undefined reference
- [ ] 1.5 `build.sh` exits non-zero on an undefined reference (now only a warning)

## 1b. Revision after the editor review (2026-12-16)

- [x] 1b.1 Premise corrected: LHL's Hoare proofs already leave assertions as metavariables (LHL Fig. 9); "Lean's `apply` cannot" removed; Fig. 4 redrawn with shape-coded marks
- [x] 1b.2 "Only invariants and contracts" restated as an aim; lemma-needing tasks fail by design, counted by cause (factorial example)
- [x] 1b.3 Contributions stated against proof-producing VCGs and FPC; related work extended (Gordon, Homeier–Martin, Simpl, VST-Floyd, CFML, IPM, Diaframe, RefinedC, FPC, mvcgen, LLM invariant work)
- [x] 1b.4 `ite`/`whileDo` handled through LHL's `ite_bw` and `strengthen`; size risk on chains of conditionals stated (tree 2^n, DAG linear)
- [x] 1b.5 Evaluation: vcgen main baseline (with and without cuts); H1–H4 falsifiable; paired size test; chain n = 2…10; check unit, failure feedback and frozen prompts defined; threats extended; §5.5 lists the plan changes
- [x] 1b.6 Status box and tense match what is built (M0, M1); plan digest printed by `results.py`
- [x] 1b.7 Factual fixes: relative completeness, partial correctness, scope vs forbidden constants, 83 vs 84 tasks; Fig. 3 at text width, Fig. 5 overlap fixed; bibliography pages
- [ ] 1b.8 Human review of the revised hypotheses ([[decisions-proposed#P1 plan revised after the editor review]]); then fold the new measurements into M3 and M5
- [ ] 1b.9 Verify the new bibliography entries against their publishers (`leanmvcgen` has no stable reference yet)
- [x] 1b.10 Publish the results-pending draft as a Zenodo preprint: DOI 10.5281/zenodo.25303799 (https://zenodo.org/records/25303799, CC BY 4.0, version `draft-2026-12-16`); results go in a new version of that record

## 2. Fill from results

- [ ] 2.1 After M2: refutation keys (`refute.*`)
- [ ] 2.2 After M3: chain keys (`m3.*`)
- [ ] 2.3 After M5: `nollm.*`, `unif.*`; check every hypothesis against them, report contradicted ones as contradicted
- [ ] 2.4 After the licence decision: `llm.*`, or state RQ5 as not run

## 3. Finish

- [ ] 3.1 `build.sh --final` passes with no pending key
- [ ] 3.2 Every claim cites a theorem, test or result key (review pass)
- [ ] 3.3 Remove the "Draft — results pending" running head
