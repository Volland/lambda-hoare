# lh-exec Specification

## Purpose
The ELPI execution layer of λHoare: a first-order mirror of LHL's syntax, of `evalExpr`/`evalBExpr`/`evalArgs` and of `BigStep`, with fuel and a havoc oracle exactly as in `LHL.Interp.run`. It comes with the `#lh_run` command and the two checks that keep the mirror faithful: clause coverage of `LHL/Core.lean`, and differential agreement with LHL's interpreter. It is untrusted and produces no theorem.

## Requirements

### Requirement: Core syntax in ELPI
`elpi/lh_ast.elpi` SHALL declare an ELPI constructor for every constructor in `LHL/Core.lean` of `IntBinOp`, `IntUnOp`, `IntCmpOp`, `BvUnOp`, `BvBinOp`, `BvCmpOp`, `Expr`, `BExpr`, `Cmd`, `Fault` and `Exit`, plus `Proc` and `Program`. Identifiers SHALL be ELPI strings. States SHALL be `st Globals Arrays Locals` finite maps, where an absent scalar reads `0` and an absent array reads `[]`, as `LHL.Interp.vals`/`arrs` and the all-zero locals of `LHL.assignParams` do.

#### Scenario: Every constructor has an ELPI counterpart
- **WHEN** `scripts/check-mirror.py` lists the constructors of the inductive types above from `LHL/Core.lean` at the pinned commit
- **THEN** each has exactly one `type` declaration in `elpi/lh_ast.elpi` whose comment names it (`% Cmd.whileDo — Core.lean:L242`)
- **AND** the script exits 0

#### Scenario: Absent names read their defaults
- **WHEN** `lh.eval` evaluates `V "y"` (local) and `G "g"` (global) in the state `st [] [] []`, and `A "a" 0` there
- **THEN** the first two give `ok 0`, and the read gives `error readOutOfBounds`, as `LHL.evalExpr` does on `LHL.Interp.mkEntry` of an empty program

### Requirement: Expression evaluation mirrors evalExpr
`elpi/lh_eval.elpi` SHALL define `lh.eval`, `lh.beval` and `lh.evalargs` with one clause block per case of `LHL.evalExpr`, `LHL.evalBExpr` and `LHL.evalArgs`, each headed with its case and line. Evaluation SHALL go left to right with the first fault winning and short-circuit `and`/`or`. `IntBinOp.div`/`mod` SHALL be Euclidean. BitVec operators SHALL compute on the `Int` reading at width `w`: unsigned `a mod 2^w`, signed `(BitVec.ofInt w a).toInt`.

#### Scenario: Euclidean division of negative numbers
- **WHEN** `lh.eval` evaluates `-7 / 2` and `-7 % 2` (`IntBinOp.div`, `IntBinOp.mod`)
- **THEN** it gives `ok (-4)` and `ok 1`, the values the `Core.lean:85–88` docstrings state, not lean-elpi's truncating `div`/`mod` results `-3` and `-1`

#### Scenario: Short circuit hides a fault
- **WHEN** `lh.beval` evaluates the guard of `LHL.Examples.searchFind`, `V "i" <? G "n" &&? A "a" (V "i") !=? V "x"`, with `i = n = 0` and `a = []`
- **THEN** it gives `ok false` and no `readOutOfBounds`

#### Scenario: BitVec wrap-around and signed reading
- **WHEN** `lh.eval` evaluates `BvBinOp.add` at width 8 on `255` and `1`, `bvSCast 8 200`, `BvBinOp.sdiv` at width 8 on `-128` and `-1`, and `BvBinOp.ashr` at width 8 on `128` and `9`
- **THEN** it gives `ok 0`, `ok (-56)`, `ok 128` (the wrapped `-128`, read unsigned) and `ok 255`, as `LHL.BvBinOp.apply` and `LHL.evalExpr` give

#### Scenario: Faults by kind
- **WHEN** `lh.eval` evaluates `100 / G "d"` with `d = 0` (`LHL.Examples.divProg`), `BvBinOp.urem` at width 32 by `0`, and `A "a" (-1)`
- **THEN** it gives `error divisionByZero`, `error moduloByZero` and `error readOutOfBounds`

#### Scenario: Evaluation agrees with LHL on random expressions
- **WHEN** `tests/Differential.lean` compares `lh.eval` with `LHL.evalExpr` on 1000 random expressions over random states (fixed seed)
- **THEN** every result agrees
- **AND** on any disagreement LHL's result is taken as correct: the case is added to `tests/Differential.lean` as a regression test and the clause is fixed, never the expectation

### Requirement: Big-step mirror with fuel
`elpi/lh_bigstep.elpi` SHALL define `lh.run Fuel Table Cmd State Oracle Outcome Deriv` (`Deriv` names the constructor used at each step), with outcomes `done R Oracle'`, `blocked` and `out_of_fuel`. It SHALL have one clause per `LHL.BigStep` constructor (39), headed `% BigStep.<ctor> — Core.lean:L<n>`, plus one clause per arm of `LHL.Interp.run` that propagates `blocked` or `out_of_fuel`, headed `% run.<case> — Interp/Sound.lean:L<n>`. Fuel SHALL be counted as `run` counts it.

#### Scenario: Fault propagates through a call
- **WHEN** `#lh_run LHL.Examples.noValProg (fuel := 10)` runs
- **THEN** the outcome is `done (error noReturnValue) []`, through the clause `BigStep.lcall_noval` over `f`'s `BigStep.skip`, as `LHL.Interp.run 10` gives

#### Scenario: Return without a value ends main
- **WHEN** `LHL.Examples.searchProg` runs with `n = 3`, `a = [5, 0, 7]` at fuel 20
- **THEN** the outcome is `done (ok (ret none S)) []` with `found = 1` in `S`'s globals, through `BigStep.lcall_ok` (where `find` returns `1` by `BigStep.retv_ok`), `BigStep.ite_true` and `BigStep.ret`

#### Scenario: False assume blocks
- **WHEN** `LHL.Examples.vacuousProg` runs at fuel 10
- **THEN** the outcome is `blocked`, as `LHL.Interp.run` gives `.blocked`

#### Scenario: Fuel runs out where run's does
- **WHEN** `LHL.Examples.arrayMax` runs with `n = 4` at every fuel from 0 to 20
- **THEN** for each fuel the outcome is `out_of_fuel` exactly when `LHL.Interp.run` at the same fuel gives `.outOfFuel`

### Requirement: Havoc choices
`havocL` and `havocG` SHALL take their value through one predicate, `lh.havoc.choose Oracle V Oracle'`. In oracle mode it takes the head of the oracle list, and `0` when the list is empty, as `LHL.Interp.run` does (`LHL/Interp/Sound.lean:89–96`). In enumeration mode an enumerator supplied as a hypothetical clause (`=>`) backtracks over candidate values and records each choice, so the recorded list replays the same run in oracle mode.

#### Scenario: Oracle drives svBug
- **WHEN** `LHL.Examples.svBug` runs with oracle `[50]` at fuel 10
- **THEN** the outcome is `done (error assertionFailed) []`
- **AND** with oracle `[]` (havoc gives 0) the outcome is `done (ok (ok S)) []`

#### Scenario: Enumerated choices replay as an oracle
- **WHEN** an enumerator over `[0, 99]` is in scope and `svBug` runs in enumeration mode
- **THEN** the solutions are, in order, a normal exit with recorded oracle `[0]` and `error assertionFailed` with recorded oracle `[99]`
- **AND** running each recorded oracle in oracle mode gives the same outcome

### Requirement: Reflection of Lean programs
λHoare SHALL read a Lean term of type `LHL.Program` into the ELPI AST by the route spike S2 chose, derived instances or `elpi/lh_reflect.elpi`. Unfolding SHALL use `lean.whnf` as spike S4 established. Integer literals SHALL be normalised to ELPI integers. Reflection SHALL fail with an error naming the Lean subterm it cannot read and its type. It SHALL never skip that subterm.

#### Scenario: All example programs reflect
- **WHEN** each of the 12 programs `arrayMax`, `arrayMaxBuggy`, `svSafe`, `svBug`, `factProg`, `clampProg`, `bytesProg`, `counterProg`, `searchProg`, `divProg`, `noValProg` and `vacuousProg` of `LHL/Examples/Programs.lean` is reflected and reified back
- **THEN** the reified term is definitionally equal to the original (`lean.defeq`)

#### Scenario: Opaque subterm is reported
- **WHEN** a program's body contains a free variable `c : LHL.Cmd`
- **THEN** reflection fails with `lh_reflect: cannot read c : LHL.Cmd (not a constructor after whnf)`

### Requirement: Run command
`#lh_run` SHALL take a program constant and optional `globals := [("n", 1)]`, `arrays := [("a", [-1])]`, `havoc := [50]` and `fuel := 100` (default 1000). It SHALL build the entry state as `LHL.Interp.mkEntry` would, with arrays cut or padded to their declared sizes. It SHALL print the outcome, the unused oracle, and the final values of every declared global scalar, global array and local of `main`, in declaration order.

#### Scenario: arrayMaxBuggy on its counterexample
- **WHEN** `#lh_run LHL.Examples.arrayMaxBuggy (globals := [("n", 1)]) (arrays := [("a", [-1])]) (fuel := 10)` runs
- **THEN** it prints `done ok` with `m = 0`, `i = 1`, `n = 1`, `a = [-1]`, checked by a `#guard_msgs` golden test

#### Scenario: Array padded to its declared size
- **WHEN** `#lh_run LHL.Examples.arrayMax (globals := [("n", 3)]) (arrays := [("a", [4])])` runs
- **THEN** the entry array is `[4, 0, 0]`, as `LHL.Interp.fit` gives, and the printed result has `m = 4`

#### Scenario: Out of fuel is reported with the fuel
- **WHEN** `#lh_run LHL.Examples.arrayMax (globals := [("n", 4)]) (fuel := 3)` runs
- **THEN** it prints `out_of_fuel after fuel 3` and no final state

### Requirement: Mirror coverage check
`scripts/check-mirror.py` SHALL parse `LHL/Core.lean` and `LHL/Interp/Sound.lean` from the pinned LHL checkout. It SHALL check that every `BigStep` constructor, every `evalExpr`/`evalBExpr`/`evalArgs` case and every propagation arm of `run` has exactly one clause block in `elpi/` whose header names it with the correct line. It SHALL exit non-zero and list each missing, duplicated, extra or mislined header. It SHALL use the Python 3.11 standard library only and run with `python3 -I`.

#### Scenario: Complete mirror passes
- **WHEN** the script runs on the M1 clauses
- **THEN** it prints `BigStep 39/39, evalExpr 11/11, evalBExpr 7/7, evalArgs 2/2, run propagation n/n` and exits 0

#### Scenario: Missing constructor fails
- **WHEN** the clause headed `% BigStep.while_true_ret — Core.lean:L565` is removed
- **THEN** the script exits 1 and prints `missing: BigStep.while_true_ret (Core.lean:L565)`

#### Scenario: Line drift is caught
- **WHEN** a header names `Core.lean:L560` for `BigStep.while_true_ok`, whose constructor starts at line 560, and LHL's pin later moves it
- **THEN** the script reports `mislined: BigStep.while_true_ok header L560, source L<new>` and exits 1

### Requirement: Oracle-mode runs are deterministic
In oracle mode, `lh.run` SHALL have exactly one solution for every program, entry state, oracle and fuel, as `LHL.Interp.run` is a function. `tests/Differential.lean` SHALL check with `std.findall` that every program and input it runs has exactly one solution.

#### Scenario: Faulting guard has one outcome
- **WHEN** a program whose loop guard reads `A "a" 5` with `a = []` runs in oracle mode at fuel 10
- **THEN** `std.findall` over `lh.run` gives exactly one solution, equal to the outcome of `LHL.Interp.run`

#### Scenario: Differential suite checks solution counts
- **WHEN** `lake test` runs `tests/Differential.lean`
- **THEN** it prints `deterministic: N/N` next to the agreement count, and fails naming the program and input of any count other than 1

### Requirement: Mirror derivations reify to BigStep terms
`lh.reify.bigstep` SHALL turn the `Deriv` of an oracle-mode run that ends in `done` into a Lean term of type `LHL.BigStep F c σ o`, closing every evaluation premise by `rfl`, and check it with `lean.infer`. The kernel SHALL accept it. M6's atomic blocks and the S3 fallback use this producer.

#### Scenario: svBug's run reifies
- **WHEN** `LHL.Examples.svBug` runs with oracle `[99]` at fuel 10 and its `Deriv` is reified
- **THEN** the kernel accepts the `LHL.BigStep` term for svBug's body from its entry state, ending in the assertion fault, and `#print axioms` on the enclosing example lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: The kernel wins over a wrong derivation
- **WHEN** a wrong clause, loaded only in this test, records `d.ite_true` where `run` takes the false branch
- **THEN** `lean.infer` rejects the reified term, the error names the constructor and the program, and the case is added to `tests/Differential.lean` as a regression

### Requirement: Differential agreement with LHL Interp
`tests/Differential.lean` SHALL compare the ELPI mirror with `LHL.Interp.run` on the same entry state, oracle and fuel, for the 12 programs of `LHL/Examples/Programs.lean` and about 200 programs that `scripts/gen-random-programs.py` generates with a fixed seed and `LHL.checkProgram` accepts. It compares outcome kind, fault kind, returned value, unused oracle and final values of all declared names. Agreement SHALL be 100%, and every past disagreement SHALL stay as a regression test.

#### Scenario: Example programs agree
- **WHEN** `lake test` runs `tests/Differential.lean`
- **THEN** all 12 example programs agree with `LHL.Interp.run` on at least three input sets each, one of which is the all-zero entry

#### Scenario: Random programs agree
- **WHEN** the 200 generated programs run, each covering loops, calls with `retv`/`ret`, `store`, `havoc` with a non-empty oracle, `assume` and BitVec operators somewhere in the set
- **THEN** every outcome agrees, and the test prints `differential: 212/212 agree`

#### Scenario: The reference wins on disagreement
- **WHEN** a generated program's mirror outcome differs from `LHL.Interp.run`
- **THEN** the test fails and names the program, inputs, oracle, fuel and both outcomes
- **AND** the fix changes ELPI clauses only, and the program is added to `tests/Differential.lean` as a named regression test before the fix lands
