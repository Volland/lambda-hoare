# `lh_opsem`: LHL's opsem method

`lh_opsem` proves `LHL.Holds spec prog` (`LHL/Core.lean:609`) from the big-step semantics alone,
inside the opsem arm's scope (`LHL.Opsem.Scope`: `Core`, `Notation`, `Interp.Sound`, `Lib.Data`): no
`WpD`, no `HoareP`, no `LHL.Lib.Eval`, no `LHL.Interp.Complete`. It uses the same certificate as the
other methods (`docs/proof-layer.md`).

The terms are M3's WP derivations read over `LambdaHoare.Opsem.SafeD`
(`LambdaHoare/Opsem/Rules.lean`), which restates `WpD`'s rules inside the opsem scope:
`elpi/lh_opsem.elpi` runs the WP clauses and maps each `WpD` rule to its `SafeD` rule by a table, so
intermediate assertions are inferred exactly as for `lh_wp`. `safe_of` turns a `SafeD` derivation
into `LHL.Safe` by induction on `LHL.BigStep`, one case per constructor (39, each headed
`-- BigStep.<ctor> — Core.lean:L<n>`, checked by `scripts/check-mirror.py --opsem`). Calls go
through the certificate's contracts: `procHolds_of_bodies` derives `LHL.ProcHolds` for all of them
from the bodies, by induction on call depth, and `holds_of_specs` is the statement the goal is
closed with.

A theorem holds of the program under LHL's semantics (LHL @1cd8c69). A failure shows nothing about
the program: the certificate or a tactic was too weak.

## A worked example

```lean
import LambdaHoare.Opsem
import clampProg            -- certs/clampProg.lean: clamp's contract

theorem clampProg_opsem_ok : LHL.Holds clampMainSpec clampProg := by
  lh_opsem cert:=LambdaHoare.Certs.clampProg.cert
```

`#lh_arm_check opsem clampProg_opsem_ok` prints `ok opsem clampProg_opsem_ok`.

## Residual goals

The residual goals are evaluation facts and arithmetic. Without `LHL.Lib.Eval`, they are evaluated
by `opsem_eval`, a `simp` set of equations restated from `LHL.Core`'s definitions in the section
`Eval` of `Rules.lean`, then closed by `first | (opsem_eval_omega <;> omega) | omega | simp_all`, then
by the `using` tactic if one is given. Errors have the format of `docs/proof-layer.md`, with the
`SafeD` rule and the `BigStep` constructors it answers.

## The rule library

`LambdaHoare/Opsem/Rules.lean` imports `LHL.Opsem.Scope` only (a `#guard_msgs` test checks it) and
stays under 600 lines (`opsem_rules_lines` in `bench/results/M4.json`), so a graded opsem submission
can inline it.
