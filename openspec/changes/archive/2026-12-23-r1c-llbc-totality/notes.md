# Notes on applying R1c

Decisions taken while applying the change, and what was tried.

## Well-formed inputs only (owner's decision, 2026-12-23)

The first wording of "Exec is total on loop-free code" had no condition on the state, and is false.
With a local that holds `v_sloan ns_nil V` (a value lent to nobody), `dob m_wr` has no clause, so
`s_drop` has no derivation: `strayLender_none` proves `exec? n … = none` for every `n`. Integers of
the wrong width and array bodies that are not lists have no clause either. The design already said
"every well-formed input". The owner approved adding the condition to the requirement; the
counterexample is a theorem in the library. The trusted signature is unchanged.

`Val.WF`, `Frs.WF`, `St.WF`, `Operand.WF`, `Rvalue.WF` and `Stmt.WF` define the condition. The proofs
also show that a loop-free run keeps the state well formed (`Exec?_sat`). They do not show it for
loops and calls, and no theorem says that a translated program starts well formed.

## `#total` (task 2.1)

lean-elpi's checker needs `#mode` declarations, which the trusted signature does not have. On a scratch
copy with the 224 modes of `gen-exec-facts.py --modes` added:

- `ity_sg` passes, and a theorem is generated;
- `eval_op`, `eval_rv`, `write`, `acc` and `locate` are rejected by mode checking: `#total` reads a
  clause's premises in the order written, and ours use an output before the premise that produces it
  (`eval_copy`: "in premise `copyk A R`, input argument 1 contains `A`, which is not ground").

Reordering the premises would change the trusted export, so all four theorems are proved by hand.

## Fuel

`ExecFn.lean` gives each premise the fuel of its clause less one; the constant 100000 is gone. For each
judgment `J` a lemma `J?_sat` gives a linear bound on the fuel, with the size and well-formedness of
the result. `fuelBound d σ` uses `stSize d σ`, a bound on the state's size after a statement of depth
`d`, which grows very fast in `d`: an rvalue such as `[x; n]` can square the size. The bound shows that
fuel exists; it is not one to compute with. `Stmt.depth` counts the size of the places, operands and
rvalues in a statement, and `sizeOf` measures the state.

## Missing-rule test (task 3.1)

`test-check-rs-mirror.py --export` deletes `binop_div_zero` from copies of the signature and the
export, regenerates the interpreter and rechecks the proofs. `Arith?_sat` in `Total/Ops.lean`, which
`eval_rvalue_total` rests on, fails on `bo_div`. The same copies without the deletion pass, so the
failure comes from the missing rule. The test names `eval_rvalue_total`. It takes about 30 s in all.

## Files

The proofs are in `rust/LambdaHoareRust/Total/{Arith,Ops,State,Access,Eval}.lean` and
`Totality.lean`. `exec?_loopfree_total` is in `Totality.lean`, not `ExecFacts.lean` as proposed,
because it rests on the expression theorems.
