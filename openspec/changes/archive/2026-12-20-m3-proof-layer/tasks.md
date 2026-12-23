## 1. Rule inventories and decisions (docs first)

- [x] 1.1 Write `tg.md/architecture/wp-rules.md`: every `WpD` constructor (17) and every `WPHelpers` lemma the clauses emit (`WpD.ite_cases`, `WpD.conseq`, `programProvable_of_specs`), with file and line at 1cd8c69; frontmatter `openspec: [lh-wp, lh-proof-layer]`
- [x] 1.2 Write `tg.md/architecture/hoare-rules.md`: every `HoareP` constructor (15) and the helpers emitted (`ite_bw`, `strengthen`, `programProvable_of_specs`); frontmatter `openspec: [lh-hoare, lh-proof-layer]`
- [x] 1.3 Record D-M3-1 … D-M3-6 from design.md in `tg.md/decisions.md` as `Decision` sections with `motivated_by` edges, `<option>` elements for the rejected alternatives and `status: accepted` once the human agrees
- [x] 1.4 Add `searchSpec` and `findSpec` to `tests/Specs.lean` with docstrings; get the human's review of both before any `searchProg` theorem counts

## 2. ELPI proof-layer core

- [x] 2.1 `elpi/lh_assn.elpi`: assertions as `term -> term`, `lh.assn` (to Lean `fun`), `lh.seq-post`, `lh.on-ok`, state reflection helpers; every predicate declared with `pred` and modes
- [x] 2.2 Residual-goal collection and `lean.infer` check before return; trace `lh.proof` counting inferred assertions by rule
- [x] 2.3 Structured error builder (rule, premise, position marker, certificate entry, goal, tactics tried, doc pointer; JSON form)
- [x] 2.4 Annotate: `% @tg: implements:: [[openspec:lh-proof-layer#Assertions are ELPI functions over states]]`, `#Intermediate assertions by higher-order unification` and `#Structured proof-layer errors` above the clause blocks that realize them

## 3. ELPI WP clauses

- [x] 3.1 `elpi/lh_wp.elpi` leaf clauses: `skip`, `lassign`, `gassign`, `store`, `havocL`, `havocG`, `assert`, `assume_true`, `assume_false`, `ret`, `retv`, each headed `% WpD.<ctor> — WP/WP.lean:L<n>`
- [x] 3.2 `seq` (second premise first, `M` by unification), `ite_true`/`ite_false`/`WpD.ite_cases`, `whileDo` with framed invariant
- [x] 3.3 `call`, `lcall` by contract; `ProcWp`/`ProgramWp` drivers emitting `LHL.WP.programProvable_of_specs`
- [x] 3.4 Annotate with `% @tg: implements::` for `[[openspec:lh-wp#lh_wp proves LHL.WP.ProgramProvable]]`, `#WP sequence assertion by unification`, `#WP guards split in Lean`, `#WP loops from certificate invariants`, `#WP calls by contract`, and `[[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP]] {confidence: partial}`

## 4. ELPI Hoare clauses

- [x] 4.1 `elpi/lh_hoare.elpi` leaf clauses (12) solving `P` under `pi`, each headed `% HoareP.<ctor> — Hoare/Hoare.lean:L<n>`
- [x] 4.2 `seq` (`R` by unification), `ite` via `LHL.Hoare.ite_bw`, `whileDo` with framed invariant; entry precondition by `LHL.Hoare.strengthen`; driver emitting `LHL.Hoare.programProvable_of_specs`
- [x] 4.3 Annotate with `% @tg: implements::` for `[[openspec:lh-hoare#lh_hoare proves LHL.Hoare.ProgramProvable]]`, `#Hoare intermediate assertions by unification`, `#Hoare conditionals by weakest precondition`, `#Hoare loops from certificate invariants`, and `[[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP]] {confidence: partial}`

## 5. Certificates

- [x] 5.1 `elpi/lh_cert.elpi` + `LambdaHoare/Cert.lean`: read `Annots` by `lean.whnf`, type check before ELPI, `findAnn` semantics, pre-order matching with errors for missing and unused entries, refuse `arity := false`
- [x] 5.2 Invariant framing: `frameAfter` computed in ELPI, emitted as inline slot equalities
- [x] 5.3 Candidate lists: filter by loop count and by execution of LHL's `evalExpr`/`evalBExpr` on small entry states (D-M3-5 as built); Lean retry loop with `saveState`, `maxCandidates`; report chosen indices; "nothing found" message with domain, fuel and no correctness claim
- [x] 5.4 `#lh_cert_audit` command
- [x] 5.5 Certificates `certs/arrayMax.lean`, `certs/factProg.lean`, `certs/clampProg.lean`, `certs/searchProg.lean` (invariants and contracts only), plus `arrayMax.candidates`
- [x] 5.6 Annotate with `@tg: implements::` for each `lh-certificates` requirement: `#Certificates are LHL Annots values`, `#Invariants are matched to loops in pre-order`, `#Two-state invariants with the body's entry state`, `#Invariants framed as in LHL's VCGen`, `#Contracts from the certificate`, `#Candidate lists tried by backtracking`, `#Certificates hold only invariants and contracts`

## 6. Lean tactics and commands

- [x] 6.1 `LambdaHoare/WP.lean`: `lh_wp cert:= | candidates:=`, residual list `wp_eval_omega | omega | simp_all`, `lh.print_term`, `lh.errors.json` options; docstrings
- [x] 6.2 `LambdaHoare/Hoare.lean`: `lh_hoare`, residual list `hoare_simp_omega | hoare_arith | omega | simp_all`
- [x] 6.3 `LambdaHoare/ArmCheck.lean`: `#lh_arm_check <arm> <thm>` reading `arms/<arm>.json` from the LHL package directory, walk as `grade/LhlCheck.lean:206`
- [x] 6.4 Annotate with `-- @tg: implements::` for `[[openspec:lh-proof-layer#ELPI builds the proof term]]`, `#Residual goals by method`, `#Proofs stay inside their arm`; and `#Axiom-clean proof-layer theorems` at the top of `tests/Axioms.lean` with `{confidence: partial}`

## 7. Scripts

- [x] 7.1 `scripts/check-mirror.py --proof`: coverage of `WpD` and `HoareP` headers against the pinned source lines
- [x] 7.2 `scripts/list-lhl-names.py`: add every LHL name the clauses emit
- [x] 7.3 `bench/run_m3.py`: measurements into `bench/results/M3.json` (times, heartbeats, term sizes, residuals, inferred assertions, certificate counts, `chain 3…7`); fails if `intermediate_in_cert ≠ 0`

## 8. Tests (one test per scenario, each with `-- @tg: verifies::` directly above it)

- [x] 8.1 `tests/Mirror.lean` / CI step: `lh-proof-layer#Proof rule clauses mirror WpD and HoareP#Full coverage passes`, `#Missing clause is named`, `#Kernel rejection means the clause is wrong`
- [x] 8.2 `tests/WP.lean`: `lh-proof-layer#Assertions are ELPI functions over states#Havoc premise under pi`, `lh-proof-layer#ELPI builds the proof term#Loop-free program leaves only arithmetic`, `#Built term is axiom-clean`; `lh-wp#lh_wp proves LHL.WP.ProgramProvable#arrayMax`, `#factProg through a recursive contract`, `#clampProg and searchProg`, `#WP theorems are axiom-clean and in the wp arm`; `lh-wp#WP sequence assertion by unification#Linear term size on a chain of conditionals`; `lh-wp#WP guards split in Lean#clamp's nested conditionals`; `lh-wp#WP loops from certificate invariants#arrayMax loop goals`; `lh-wp#WP calls by contract#clamp call in main`
- [x] 8.3 `tests/Hoare.lean`: `lh-proof-layer#Intermediate assertions by higher-order unification#arrayMax sequence assertions inferred`; `lh-hoare#lh_hoare proves LHL.Hoare.ProgramProvable#The four M3 programs`, `#Hoare theorems are axiom-clean and in the hoare arm`; `lh-hoare#Hoare intermediate assertions by unification#Leaf precondition of an assignment`, `#Nothing is asked of the certificate between commands`; `lh-hoare#Hoare conditionals by weakest precondition#searchProg's final conditional`; `lh-hoare#Hoare loops from certificate invariants#searchFind's short-circuit guard`
- [x] 8.4 `tests/ArmCheck.lean`: `lh-proof-layer#Residual goals by method#Hoare residuals use no WP helper`, `lh-proof-layer#Proofs stay inside their arm#WP proof of arrayMax is in the wp arm`, `#Use of Safe is caught`, `#lhl-check wins over the arm check` (regression section, filled from M5 on)
- [x] 8.5 `tests/Errors.lean` (`#guard_msgs`): `lh-proof-layer#Structured proof-layer errors#Too weak invariant for arrayMax`
- [x] 8.6 `tests/Cert.lean`: every scenario of `lh-certificates` (`#arrayMax certificate read`, `#Wrong type refused`, `#A cut is refused`, `#Empty cuts are accepted by VCGen` (in M4's `tests/Vcgen.lean`), `#searchFind has one loop`, `#Extra invariant reported`, `#arrayMax invariant mentions the entry array`, `#maxInv is inlined`, `#Irreducible certificate constant refused`, `#VCGen invariant reused by Hoare`, `#factProg recursion by its own contract`, `#Missing callee contract is named`, `#main's spec is not read`, `#arity false refused`, `#Wrong candidate filtered by execution`, `#No candidate works`); `#Measured on the four M3 programs` verified by a CI step running `bench/run_m3.py`, annotated in that script
- [x] 8.7 Add every new theorem (`*_wp_ok`, `*_hoare_ok`, `svSafe_wp_ok`, `chain*_wp_ok`) to `tests/Axioms.lean` under `#guard_msgs`; annotate `lh-proof-layer#Axiom-clean proof-layer theorems#Axioms of the M3 theorems`

## 9. Docs and graph

- [x] 9.1 `docs/proof-layer.md` with the anchors the errors point to (`#loop-invariants`, `#contracts`, `#cuts`, `#candidates`, `#residual-goals`) and one worked certificate
- [x] 9.2 Update `tg.md/glossary.md` (`Proof layer`, `Certificate`, `Intermediate assertion`) and the overview to point at the capabilities; list `lh-proof-layer`, `lh-certificates` in the explaining file's `openspec:` frontmatter
- [x] 9.3 Update `changes#M3 — Proof layer: WP and Hoare` in `tg.md/changes.md`: status `applied`, `cites::` edges to the new D-M3 decisions

## 10. Validation

- [x] 10.1 `lake build` and `lake test`
- [x] 10.2 `python3 scripts/check-mirror.py` (execution and `--proof`)
- [x] 10.3 `openspec validate m3-proof-layer --strict`
- [x] 10.4 `tg check` and `tg ontology check`
- [x] 10.5 `tg trace lh-proof-layer --gaps`, `tg trace lh-certificates --gaps`, `tg trace lh-wp --gaps`, `tg trace lh-hoare --gaps`; close every gap
- [x] 10.6 `CHANGELOG.md` entry: theorems added, `bench/results/M3.json` headline numbers, axioms audit output
