## 1. Rule inventories and decisions

- [x] 1.1 Write `tg.md/architecture/vcgen-rules.md`: every equation of `annotAux`, `vcj`, `rel` with its line at 1cd8c69, and the markers; frontmatter `openspec: [lh-vcgen]`
- [x] 1.2 Write `tg.md/architecture/opsem-rules.md`: the 39 `BigStep` constructors grouped by the `SafeD` rule they answer (as built: one `safe_of` case per constructor); frontmatter `openspec: [lh-opsem]`
- [x] 1.3 Record D-M4-1, D-M4-2, D-M4-3 from design.md in `tg.md/decisions.md` as `Decision` sections with `motivated_by` edges and `<option>` elements for the rejected alternatives

## 2. ELPI VCGen clauses

- [x] 2.1 `elpi/lh_vcgen.elpi`: `annotAux` (15 equations) and `Ix` arithmetic, each headed `% annotAux.<case> — Vcgen/Vcgen.lean:L<n>`
- [x] 2.2 `vcj` (16 equations) and `rel` (15 equations) with markers, headed likewise
- [x] 2.3 Defeq check per procedure against `ProcVC`/`MainVC` with the first differing marker path on mismatch
- [x] 2.4 Splitter: proof skeleton and tagged residual goals (`<proc>.<kind><k>.<label>`, hypotheses `inv1`, `guard1`, `wframe1`, `callpost1`, `cond2`)
- [x] 2.5 Annotate with `% @tg: implements::` for `[[openspec:lh-vcgen#VC clauses mirror vcj]]`, `#ELPI conditions agree with vcj by definitional equality`, `#VC goals carry LHL's marker names`

## 3. Opsem rule library (Lean)

- [x] 3.1 `LambdaHoare/Opsem/Rules.lean` importing only `LHL.Opsem.Scope`: the `SafeD` rules and `safe_of`, one case per `BigStep` constructor (as built, decision "Opsem rules as an inductive with one soundness theorem")
- [x] 3.2 `SafeD.seq (M)`, `SafeD.ite_cases`, `SafeD.whileDo (I)`, sound by induction on the derivation
- [x] 3.3 `SafeD.call`, `SafeD.lcall`, `procHolds_of_bodies` by induction on call depth; `holds_of_main` wrapper for `LHL.Holds`
- [x] 3.4 Annotate with `-- @tg: implements::` for `[[openspec:lh-opsem#Safe rules by BigStep inversion]]`, `#Opsem sequence and loop rules`, `#Recursive calls by contract in opsem`, `#Opsem rule library is small enough to inline`

## 4. ELPI opsem clauses

- [x] 4.1 `elpi/lh_opsem.elpi`: M3's WP clauses with the `WpD`→`SafeD` rule table; evaluation facts by `rfl`; residuals `omega | simp_all`
- [x] 4.2 Annotate with `% @tg: implements:: [[openspec:lh-opsem#Opsem proofs stay inside the opsem scope]] {confidence: partial}`

## 5. Lean tactics

- [x] 5.1 `LambdaHoare/Vcgen.lean`: `lh_vcgen cert:=` with the D-M4-3 split, residuals `vc_arith | omega | simp_all`, `lh.discharge` option, M3 error format with `docs/vcgen.md`
- [x] 5.2 `LambdaHoare/Opsem.lean`: `lh_opsem cert:=`, error format with `docs/opsem.md`
- [x] 5.3 Annotate with `-- @tg: implements::` for `[[openspec:lh-vcgen#lh_vcgen proves LHL.Vcgen.ProgramProvable]]`, `#One certificate for every method`, `#Structured VCGen errors`, and `[[openspec:lh-opsem#lh_opsem proves LHL.Holds]]`

## 6. Scripts and measurements

- [x] 6.1 `scripts/check-mirror.py --vcgen` (`vcj`, `rel`, `annotAux`) and `--opsem` (39 `BigStep` constructors inverted once)
- [x] 6.2 `scripts/list-lhl-names.py`: add `vcj`, `rel`, `annotAux`, markers, `ProcVC`, `MainVC`, `ProgramProvable.intro`, `Safe`, `ProcHolds`
- [x] 6.3 `bench/run_m4.py` writing `bench/results/M4.json` (VC and defeq times, sizes, residuals, kernel times, heartbeats, `opsem_rules_lines`, comparison with LHL reference proofs)

## 7. Tests (one test per scenario, each with `-- @tg: verifies::` directly above it)

- [x] 7.1 `tests/Vcgen.lean`: `lh-vcgen#lh_vcgen proves LHL.Vcgen.ProgramProvable#The four programs in VCGen`; `lh-vcgen#ELPI conditions agree with vcj by definitional equality#arrayMax conditions agree`, `#LHL's vcj wins on disagreement`; `lh-vcgen#VC goals carry LHL's marker names#arrayMax goal names`; `lh-vcgen#One certificate for every method#arrayMax certificate shared`
- [x] 7.2 `tests/Errors.lean`: `lh-vcgen#Structured VCGen errors#Invariant not inductive`
- [x] 7.3 CI step for `check-mirror.py`, annotated in the script: `lh-vcgen#VC clauses mirror vcj#VCGen coverage passes`, `lh-opsem#Safe rules by BigStep inversion#Opsem coverage passes`
- [x] 7.4 `tests/Opsem.lean`: `lh-opsem#lh_opsem proves LHL.Holds#The four programs in opsem`; `lh-opsem#Safe rules by BigStep inversion#BigStep wins on disagreement`; `lh-opsem#Opsem sequence and loop rules#arrayMax loop in opsem`; `lh-opsem#Recursive calls by contract in opsem#factProg in opsem`; `lh-opsem#Opsem proofs stay inside the opsem scope#Rule library imports only the scope`
- [x] 7.5 `tests/ArmCheck.lean`: `lh-vcgen#lh_vcgen proves LHL.Vcgen.ProgramProvable#VCGen theorems are axiom-clean and in the vcgen arm` (arm half), `lh-opsem#Opsem proofs stay inside the opsem scope#Opsem arm check`
- [x] 7.6 `bench/run_m4.py` CI step: `lh-opsem#Opsem rule library is small enough to inline#Rule library size recorded`
- [x] 7.7 Add every new theorem (`*_vcgen_ok`, `*_opsem_ok`, the public lemmas of `Rules.lean`) to `tests/Axioms.lean` under `#guard_msgs`; annotate `lh-opsem#lh_opsem proves LHL.Holds#Opsem theorems are axiom-clean` and the axioms half of the VCGen arm scenario

## 8. Docs and graph

- [x] 8.1 `docs/vcgen.md` and `docs/opsem.md` with the anchors errors point to, and one worked example each
- [x] 8.2 Update `tg.md/glossary.md` (`Method`, `Proof layer`) and list `lh-vcgen`, `lh-opsem` in the explaining file's `openspec:` frontmatter
- [x] 8.3 Update `changes#M4 — VCGen and opsem` in `tg.md/changes.md`: status `applied`, `cites::` edges to D-M4-1…3

## 9. Validation

- [x] 9.1 `lake build` and `lake test`
- [x] 9.2 `python3 scripts/check-mirror.py` (all modes)
- [x] 9.3 `openspec validate m4-vcgen-opsem --strict`
- [x] 9.4 `tg check` and `tg ontology check`
- [x] 9.5 `tg trace lh-vcgen --gaps` and `tg trace lh-opsem --gaps`; close every gap
- [x] 9.6 `CHANGELOG.md` entry: theorems added per method, `bench/results/M4.json` headline numbers, axioms audit output
