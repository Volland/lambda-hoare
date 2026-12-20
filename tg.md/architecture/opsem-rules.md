---
type: Concept
openspec: [lh-opsem]
---
# Opsem rules

The opsem rule library (`LambdaHoare/Opsem/Rules.lean`): `SafeD`, `WpD`'s rules restated over the opsem scope, and its soundness `safe_of`, which inverts each of the 39 `BigStep` constructors (`LHL/Core.lean` at LHL 1cd8c69) once.

## Inversions

`safe_of` turns a `SafeD` derivation into `LHL.Safe` by induction on the `BigStep` derivation; each case is headed `-- BigStep.<ctor> — Core.lean:L<n>`, checked by `scripts/check-mirror.py --opsem`.

- defines:: [[openspec:lh-opsem#Safe rules by BigStep inversion]]

| Constructor | Source | Case in Rules.lean | Rule it answers |
|---|---|---|---|
| `BigStep.skip` | `Core.lean:431` | `Rules.lean:84` | `SafeD.skip` |
| `BigStep.lassign_ok` | `Core.lean:433` | `Rules.lean:86` | `SafeD.lassign` |
| `BigStep.lassign_err` | `Core.lean:436` | `Rules.lean:89` | `SafeD.lassign` |
| `BigStep.gassign_ok` | `Core.lean:439` | `Rules.lean:91` | `SafeD.gassign` |
| `BigStep.gassign_err` | `Core.lean:442` | `Rules.lean:94` | `SafeD.gassign` |
| `BigStep.store_ok` | `Core.lean:445` | `Rules.lean:96` | `SafeD.store` |
| `BigStep.store_oob` | `Core.lean:452` | `Rules.lean:100` | `SafeD.store` |
| `BigStep.store_err_idx` | `Core.lean:457` | `Rules.lean:104` | `SafeD.store` |
| `BigStep.store_err_val` | `Core.lean:460` | `Rules.lean:106` | `SafeD.store` |
| `BigStep.havocL` | `Core.lean:464` | `Rules.lean:110` | `SafeD.havocL` |
| `BigStep.havocG` | `Core.lean:466` | `Rules.lean:112` | `SafeD.havocG` |
| `BigStep.assert_ok` | `Core.lean:468` | `Rules.lean:114` | `SafeD.assert` |
| `BigStep.assert_false` | `Core.lean:471` | `Rules.lean:116` | `SafeD.assert` |
| `BigStep.assert_err` | `Core.lean:474` | `Rules.lean:118` | `SafeD.assert` |
| `BigStep.assume_ok` | `Core.lean:477` | `Rules.lean:120` | `SafeD.assume_true / assume_false` |
| `BigStep.assume_err` | `Core.lean:480` | `Rules.lean:125` | `SafeD.assume_true / assume_false` |
| `BigStep.ret` | `Core.lean:483` | `Rules.lean:130` | `SafeD.ret` |
| `BigStep.retv_ok` | `Core.lean:485` | `Rules.lean:132` | `SafeD.retv` |
| `BigStep.retv_err` | `Core.lean:488` | `Rules.lean:135` | `SafeD.retv` |
| `BigStep.call_err_args` | `Core.lean:491` | `Rules.lean:137` | `SafeD.call` |
| `BigStep.call_undef` | `Core.lean:494` | `Rules.lean:139` | `SafeD.call` |
| `BigStep.call_err_body` | `Core.lean:498` | `Rules.lean:143` | `SafeD.call` |
| `BigStep.call_ok` | `Core.lean:503` | `Rules.lean:149` | `SafeD.call` |
| `BigStep.lcall_err_args` | `Core.lean:509` | `Rules.lean:156` | `SafeD.lcall` |
| `BigStep.lcall_undef` | `Core.lean:512` | `Rules.lean:158` | `SafeD.lcall` |
| `BigStep.lcall_err_body` | `Core.lean:516` | `Rules.lean:162` | `SafeD.lcall` |
| `BigStep.lcall_ok` | `Core.lean:521` | `Rules.lean:168` | `SafeD.lcall` |
| `BigStep.lcall_noval` | `Core.lean:527` | `Rules.lean:177` | `SafeD.lcall` |
| `BigStep.seq_err` | `Core.lean:533` | `Rules.lean:186` | `SafeD.seq` |
| `BigStep.seq_ret` | `Core.lean:536` | `Rules.lean:189` | `SafeD.seq` |
| `BigStep.seq_ok` | `Core.lean:539` | `Rules.lean:193` | `SafeD.seq` |
| `BigStep.ite_err` | `Core.lean:543` | `Rules.lean:197` | `SafeD.ite_true / ite_false` |
| `BigStep.ite_true` | `Core.lean:546` | `Rules.lean:202` | `SafeD.ite_true / ite_false` |
| `BigStep.ite_false` | `Core.lean:550` | `Rules.lean:207` | `SafeD.ite_true / ite_false` |
| `BigStep.while_err` | `Core.lean:554` | `Rules.lean:212` | `SafeD.whileDo` |
| `BigStep.while_false` | `Core.lean:557` | `Rules.lean:216` | `SafeD.whileDo` |
| `BigStep.while_true_ok` | `Core.lean:560` | `Rules.lean:219` | `SafeD.whileDo` |
| `BigStep.while_true_ret` | `Core.lean:565` | `Rules.lean:225` | `SafeD.whileDo` |
| `BigStep.while_true_err` | `Core.lean:569` | `Rules.lean:230` | `SafeD.whileDo` |

## Contracts

Calls go through a certificate contract, and `procHolds_of_bodies` derives `LHL.ProcHolds` for every contract at once from the bodies' `SafeD` derivations, by induction on call depth.

`specContracts` reads the certificate's contracts (the arity check in the precondition); `holds_of_specs` is the statement `lh_opsem` closes the goal with.

- defines:: [[openspec:lh-opsem#Recursive calls by contract in opsem]]

## Evaluation

The section `Eval` restates, from `LHL.Core`'s definitions, the evaluation equations `wp_eval` gets from `LHL.Lib.Eval` (out of the opsem scope); `opsem_eval` and `opsem_eval_omega` rewrite with them.

- defines:: [[openspec:lh-opsem#Opsem proofs stay inside the opsem scope]]
