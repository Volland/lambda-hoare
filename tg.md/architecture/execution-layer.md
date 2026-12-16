---
type: Concept
openspec: [lh-exec]
---
# Execution layer

The first-order ELPI mirror of LHL's syntax, evaluation and `run`, with `#lh_run`, `#lh_reify` and the checks that hold it to `LHL/Core.lean`. It is untrusted: only reified derivations become theorems, and the kernel checks them.

## AST

`elpi/lh_ast.elpi` has one `type` per constructor of LHL's syntax and result types. Each is prefixed by its type and commented with its source line.

- defines:: [[openspec:lh-exec#Core syntax in ELPI]]

Prefixes: `e.` Expr, `b.` BExpr, `c.` Cmd, `ib.`/`iu.`/`ic.`/`bu.`/`bb.`/`bc.` operators, `f.` Fault, `x.` Exit. Names are strings. States are `st Globals Arrays Locals` association lists, where an absent scalar reads `0` and an absent array `[]`. Results are `r.ok V` or `r.err K`. Outcomes are `o.done R Oracle`, `o.blocked` and `o.out_of_fuel`. `Deriv` nodes are `d.<BigStep ctor>`.

## Evaluation

`elpi/lh_eval.elpi` has one clause block per case of `evalExpr`, `evalBExpr` and `evalArgs`, left to right, with the first fault winning and short-circuit `and`/`or`.

- defines:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr]]

Division is Euclidean, and BitVec operators work on the unsigned and signed readings at width `w` ([[decisions#Euclidean division and bitwise operators computed in ELPI clauses]]).

## Fuel and outcomes

`lh.run Fuel Table Cmd State Oracle Outcome Deriv` follows `LHL.Interp.run` arm by arm: fuel `0` is `out_of_fuel`, and each command spends one unit.

- defines:: [[openspec:lh-exec#Big-step mirror with fuel]]

Sub-commands, loop iterations and callee bodies run on the remaining fuel. A `done` clause is a `BigStep` constructor, and a propagation clause is one of `run`'s `blocked`/`outOfFuel` arms. Sub-runs are made once and their outcome dispatched, so a run in oracle mode has exactly one solution ([[decisions#Mirror run, not only BigStep]]).

## Oracle

`lh.havoc.choose` is the only source of havoc values. With `orc L` it takes the head of `L`, or `0` when `L` is empty.

- defines:: [[openspec:lh-exec#Havoc choices]]

With `enum R` it backtracks over `lh.havoc.candidate V` clauses supplied by `=>`, and records each choice. `lh.enum.replay` replays the reversed record in oracle mode.

## Reflection

`elpi/lh_reflect.elpi` reads a Lean `LHL.Program` term into the AST through `lean.whnf`, one clause per constructor. `LambdaHoare/Reflect.lean` holds the round-trip command.

- defines:: [[openspec:lh-exec#Reflection of Lean programs]]

A subterm that is not a constructor after `whnf` is an error: `lh_reflect: cannot read c : LHL.Cmd (not a constructor after whnf)`. It is never skipped ([[decisions#Reflection of LHL syntax by hand]]).

## Run command

`#lh_run P (globals := …) (arrays := …) (havoc := …) (fuel := n)` builds the entry state as `LHL.Interp.mkEntry` does, runs `main` and prints one observation per line.

- defines:: [[openspec:lh-exec#Run command]]

The lines are `done ok`/`done ret [v]`/`done error <fault>`, `blocked` or `out_of_fuel after fuel n`, then `oracle left: […]`, then the declared globals, arrays and `main`'s locals in declaration order.

## Store

A `store` evaluates the index, then the value. It writes only when `0 ≤ i < len`; otherwise it faults with `writeOutOfBounds` (`BigStep.store_oob`).

- defines:: [[openspec:lh-exec#Big-step mirror with fuel]]

An error that names `BigStep.store_ok` with "no clause applies" means the index was out of range and `store_oob` should have fired: check the array's declared size in the entry state.

## Reification

`#lh_reify name P …` reifies a `done` run's `Deriv` into an `LHL.BigStep` term (`elpi/lh_reify.elpi`) and adds it as theorem `name`.

- defines:: [[openspec:lh-exec#Mirror derivations reify to BigStep terms]]

Lean elaborates the term from source text and the kernel checks it ([[decisions#Reified derivations are checked by elaboration]]). A wrong derivation fails with `lh_reify: BigStep.<root> rejected for <program>: <Lean error>`.

## Checks

`scripts/check-mirror.py` holds every clause header to its line in the pinned LHL sources, and `scripts/list-lhl-names.py` checks that every LHL name the layer uses still exists.

- defines:: [[openspec:lh-exec#Mirror coverage check]]
- defines:: [[openspec:lh-exec#Differential agreement with LHL Interp]]
- defines:: [[openspec:lh-exec#Oracle-mode runs are deterministic]]

`tests/Differential.lean` compares the mirror with `LHL.Interp.run` on 212 programs and with `LHL.evalExpr` on 1000 expressions, and counts solutions with `std.findall`. Lake rebuilds the Lean modules when an `elpi/*.elpi` file changes (`input_dir elpiSources` in `lakefile.lean`).
