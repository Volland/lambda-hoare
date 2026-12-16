# `lh_vcgen`: LHL's VCGen method

`lh_vcgen` proves `LHL.Vcgen.ProgramProvable spec prog`, LHL's VCGen task statement
(`LHL/Vcgen/Vcgen.lean:610`), from the same certificate as `lh_wp` and `lh_hoare`
(`docs/proof-layer.md`). It closes the goal with `ProgramProvable.intro A invs [] procs main`: `A` is
the certificate without `main`'s entry, `invs` are `main`'s invariants, and λHoare certificates
hold no cut.

For each certificate procedure and for `main`, ELPI (`elpi/lh_vcgen.elpi`) annotates the body
(`annotAux`), computes its conditions (`vcj`, `rel`, one clause per equation) with LHL's markers,
and builds a proof skeleton: `And.intro` per conjunction, a `fun` per hypothesis and binder, a
tagged goal at each leaf. Lean then checks the conditions against LHL's `vcj` by definitional
equality, **before** any proof is built, and elaborates the skeleton. The residual goals are handed
to LHL's own tactics: `vc_gen`, `vc_intros`, `vc_entry`, then `first | vc_arith | omega | simp_all`,
then the `using` tactic if one is given. ELPI and the tactics are untrusted; the kernel checks the
result.

A theorem holds of the program under LHL's semantics (LHL @1cd8c69). A failure shows nothing about
the program: the certificate or a tactic was too weak.

## A worked example

```lean
import LambdaHoare.Vcgen
import arrayMax             -- certs/arrayMax.lean: LHL's own maxInv

theorem arrayMax_vcgen_ok : LHL.Vcgen.ProgramProvable arrayMaxSpec arrayMax := by
  lh_vcgen cert:=LambdaHoare.Certs.arrayMax.cert using
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_3 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this
```

`set_option trace.lh.proof true` shows the check and the goals:

```
[lh.proof] main: the ELPI conditions agree with LHL.Vcgen.vcj
[lh.proof] 7 residual goals: main.assign1.eval, main.while1.entry, main.if1.eval, main.assign3.eval,
  main.while1.inductive, main.while1.inductive.frame, main.post
```

The `using` tactic is LHL's own proof of the exit (`LHL/Examples/Vcgen.lean:84`): after `vc_intros`
the hypotheses carry LHL's names (`inv1_3`, `h`).

## Goal names

A goal's tag is the procedure, then LHL's markers from the innermost `Rest`: `At` gives
`<kind><k>` (`while1`, `call2`), `Lbl` its label (`entry`, `inductive`, `frame`, `post`, `pre`,
`then`). Hypotheses are named `<kind><k>`: `inv1`, `wframe1`, `guard1`, `cond1`, `callpost1`. An
evaluation fact ELPI cannot reduce (an array read, a division) is a goal of its own, `<…>.eval`.

`set_option lh.discharge false in lh_vcgen …` stops before the residual goals and leaves them
open: `lh_goal_tags` lists them, `case main.post => …` addresses one, and `lh_vcgen_close (using
tac)?` closes the rest as `lh_vcgen` would have.

## Disagreement with vcj

The check compares the conditions ELPI computed with `vcj`'s, unfolded by Lean. A difference stops
the tactic with the first marker path where they part:

```
lh_vcgen: vc mismatch at main/while1/wframe: an ELPI clause of elpi/lh_vcgen.elpi disagrees with
LHL.Vcgen.vcj (LHL/Vcgen/Vcgen.lean:L516); LHL wins
```

LHL wins: the clause is fixed to match the equation (headed `% vcj.<case> — Vcgen/Vcgen.lean:L<n>`)
and a regression test is added. `scripts/check-mirror.py --vcgen` holds one header per equation of
`vcj`, `rel` and `annotAux`.

## Loops

A goal under `while<k>` is about the loop's invariant, `<cert>.<proc>.invs[k-1]`:
`entry` (the invariant at the loop's entry), `inductive` (the body restores it), `inductive.frame`
(the body keeps the slots it does not write; `vcj` adds the frame itself, so certificate invariants
stay unframed). A non-inductive invariant fails at `main.while1.inductive`:

```
lh_vcgen: failed
  rule:     vcj.whileDo — Vcgen/Vcgen.lean:L568, premise inductive
  position: main.while1.inductive
  entry:    arrayMax.cert.main.invs[0]
```

## Calls

A call checks the callee's contract (`callVC`, `Vcgen/Vcgen.lean:435`): `callee` (the procedure
exists, by `rfl`), `pre` (the contract's precondition with the arity check) and, from every exit the
postcondition admits (`callpost<k>`), the rest. A returning callee's exit is read through its
`Contract.returning` postcondition (`LambdaHoare.Vcgen.retThen_returning`).

## Residual goals

Every hypothesis is reverted and LHL's `vc_gen` (with the program's, spec's and certificate's
definitions), `vc_intros` and `vc_entry` run before `first | vc_arith | omega | simp_all`; the
`using` tactic is tried last on what is left. The `lh.proof` trace counts the goals each closed;
`bench/results/M4.json` records them per theorem.
