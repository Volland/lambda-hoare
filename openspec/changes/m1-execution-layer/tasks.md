## 1. AST and evaluation (ELPI)

- [ ] 1.1 `elpi/lh_ast.elpi`: `pred`/`type` declarations for every constructor of the operator types, `Expr`, `BExpr`, `Cmd`, `Fault`, `Exit`, `Proc`, `Program`; states `st Globals Arrays Locals` with default-reading lookups; each declaration commented `% <Type>.<ctor> — Core.lean:L<n>`
- [ ] 1.2 `elpi/lh_eval.elpi` (integer part): `lh.eval` cases `lit`, `lvar`, `gvar`, `aread`, `intBinop`, `intUnop`; `lh.ediv`/`lh.emod` (Euclidean from `div`/`mod`); faults left to right
- [ ] 1.3 `elpi/lh_eval.elpi` (BitVec part): `lh.pow2`, `lh.bmod`, bitwise `and`/`or`/`xor` by bit recursion, `shl`/`lshr`/`ashr` with shift amounts `≥ w`, `udiv`/`urem`/`sdiv`/`srem` with zero-divisor faults; `bvLit`, `bvCast`, `bvSCast`, `bvUnop`, `bvBinop`
- [ ] 1.4 `lh.beval` (7 cases, short circuit) and `lh.evalargs` (2 cases)

## 2. Big-step mirror (ELPI)

- [ ] 2.1 `elpi/lh_bigstep.elpi`: `lh.run` clauses for the 19 single-step constructors (`skip` through `retv_err`, including `havocL`, `havocG`) with fuel and `Deriv`
- [ ] 2.2 Call constructors (`call_*`, `lcall_*`, 9 clauses) with `calleeEntry` (caller globals, parameters bound over all-zero locals, as `LHL.assignParams`) and the return rules
- [ ] 2.3 `seq_*`, `ite_*`, `while_*` (11 clauses) and the `run` propagation arms for `blocked` and `out_of_fuel`, each headed `% run.<case> — Interp/Sound.lean:L<n>`
- [ ] 2.4 `lh.havoc.choose`: oracle mode (head, else 0) and the enumeration hook taken from a `=>` clause; recorded choices returned as the used oracle

## 3. Reflection and command (Lean)

- [ ] 3.1 `LambdaHoare/Reflect.lean` and `elpi/lh_reflect.elpi` (or derived instances) by the route recorded for S2/S4; literal normalisation; error naming the unreadable subterm and its type
- [ ] 3.2 `LambdaHoare/Run.lean`: `#lh_run` with `globals`, `arrays`, `havoc`, `fuel`; entry state as `LHL.Interp.mkEntry` (arrays fit to declared sizes); output in declaration order; structured error format of design.md

## 4. Scripts

- [ ] 4.1 `scripts/check-mirror.py`: parse `Core.lean` and `Interp/Sound.lean` from the pinned checkout in `.lake/packages`; match clause headers; report missing, duplicate, extra and mislined; standard library, `python3 -I`, sorted output
- [ ] 4.2 `scripts/gen-random-programs.py`: fixed seed, about 200 programs in `LHL.Notation` with inputs, oracle and fuel, weighted to hit all 39 constructors and BitVec boundaries; writes `tests/Differential/Gen.lean`
- [ ] 4.3 `scripts/list-lhl-names.py`: list LHL constants named in clause headers and Lean files; fail when one is missing at the pin

## 5. Tests

- [ ] 5.1 `tests/Mirror.lean`: golden `#guard_msgs` tests for `lh.eval`/`lh.beval` cases (Euclidean division, short circuit, BitVec, faults, defaults)
- [ ] 5.2 `tests/Differential.lean`: 12 example programs × at least three input sets; 1000 random expressions against `LHL.evalExpr`; the generated programs against `LHL.Interp.run`; prints `differential: N/N agree`
- [ ] 5.3 `tests/Run.lean`: `#lh_run` golden tests for `arrayMaxBuggy`, `arrayMax` (padding), out of fuel, `noValProg`, `searchProg`, `vacuousProg`, `svBug` with oracles `[50]` and `[]`
- [ ] 5.4 Regression section in `tests/Differential.lean` for every disagreement found while building (reference wins; clause fixed after the test lands)
- [ ] 5.4a `elpi/lh_reify.elpi`: `lh.reify.bigstep`, one clause per `Deriv` node, `rfl` for evaluation premises; `% @tg: implements:: [[openspec:lh-exec#Mirror derivations reify to BigStep terms]]`; tests `tests/Reify.lean` with `-- @tg: verifies::` on `#svBug's run reifies` and `#The kernel wins over a wrong derivation`
- [ ] 5.4b Solution-count check in `tests/Differential.lean`; `-- @tg: implements:: [[openspec:lh-exec#Oracle-mode runs are deterministic]]`; `-- @tg: verifies::` on `#Faulting guard has one outcome` and `#Differential suite checks solution counts`
- [ ] 5.5 `tests/Axioms.lean`: M1 adds no theorem; add a `#guard_msgs` check that `LambdaHoare.Run` and `LambdaHoare.Reflect` declare no `axiom`

## 6. Annotations

- [ ] 6.1 `% @tg: implements:: [[openspec:lh-exec#Core syntax in ELPI]]` at the top of `elpi/lh_ast.elpi`
- [ ] 6.2 `% @tg: implements:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr]]` above the `lh.eval`, `lh.beval`, `lh.evalargs` blocks
- [ ] 6.3 `% @tg: implements:: [[openspec:lh-exec#Big-step mirror with fuel]]` above `lh.run`
- [ ] 6.4 `% @tg: implements:: [[openspec:lh-exec#Havoc choices]]` above `lh.havoc.choose`
- [ ] 6.5 `-- @tg: implements:: [[openspec:lh-exec#Reflection of Lean programs]]` in `LambdaHoare/Reflect.lean` (and `%` in `elpi/lh_reflect.elpi`)
- [ ] 6.6 `-- @tg: implements:: [[openspec:lh-exec#Run command]]` above the `#lh_run` elaborator
- [ ] 6.7 `# @tg: implements:: [[openspec:lh-exec#Mirror coverage check]]` in `scripts/check-mirror.py`
- [ ] 6.8 `-- @tg: implements:: [[openspec:lh-exec#Differential agreement with LHL Interp]] {confidence: partial}` in `tests/Differential.lean`'s harness (full once the random suite lands)
- [ ] 6.9 `@tg: verifies::` above each test, one per scenario of `Core syntax in ELPI`: `#Every constructor has an ELPI counterpart`, `#Absent names read their defaults`
- [ ] 6.10 `@tg: verifies::` for `Expression evaluation mirrors evalExpr`: `#Euclidean division of negative numbers`, `#Short circuit hides a fault`, `#BitVec wrap-around and signed reading`, `#Faults by kind`, `#Evaluation agrees with LHL on random expressions`
- [ ] 6.11 `@tg: verifies::` for `Big-step mirror with fuel`: `#Fault propagates through a call`, `#Return without a value ends main`, `#False assume blocks`, `#Fuel runs out where run's does`
- [ ] 6.12 `@tg: verifies::` for `Havoc choices`: `#Oracle drives svBug`, `#Enumerated choices replay as an oracle`
- [ ] 6.13 `@tg: verifies::` for `Reflection of Lean programs`: `#All example programs reflect`, `#Opaque subterm is reported`
- [ ] 6.14 `@tg: verifies::` for `Run command`: `#arrayMaxBuggy on its counterexample`, `#Array padded to its declared size`, `#Out of fuel is reported with the fuel`
- [ ] 6.15 `@tg: verifies::` for `Mirror coverage check`: `#Complete mirror passes`, `#Missing constructor fails`, `#Line drift is caught`
- [ ] 6.16 `@tg: verifies::` for `Differential agreement with LHL Interp`: `#Example programs agree`, `#Random programs agree`, `#The reference wins on disagreement`

## 7. tg.md and docs

- [ ] 7.1 Record in `tg.md/decisions.md` as typed `Decision` sections: "Euclidean division and bitwise operators computed in ELPI clauses" and "Mirror run, not only BigStep" (`motivated_by::` [[decisions#Two layers in ELPI over the LHL kernel]], `<option>` elements for the rejected routes); only edge names from `tg ontology`
- [ ] 7.2 New `tg.md/architecture/execution-layer.md` (frontmatter `openspec: [lh-exec]`): AST, evaluation, fuel, oracle, reflection, `#lh_run`, error format; one section per error `doc:` pointer
- [ ] 7.3 Update `tg.md/changes.md#M1 — Execution layer`: status `applied`, decisions realized
- [ ] 7.4 CI job A gains `python3 -I scripts/check-mirror.py` and `python3 -I scripts/list-lhl-names.py`

## 8. Validation

- [ ] 8.1 `lake build` and `lake test`
- [ ] 8.2 `python3 -I scripts/check-mirror.py` prints full coverage
- [ ] 8.3 `openspec validate m1-execution-layer --strict`
- [ ] 8.4 `tg check` and `tg ontology check`
- [ ] 8.5 `tg trace lh-exec --gaps`; close every gap
- [ ] 8.6 Measurements to `bench/results/M1.json`; `CHANGELOG.md` entry (mirror coverage, differential count, regression tests added)
