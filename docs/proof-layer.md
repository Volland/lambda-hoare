# The proof layer: `lh_wp` and `lh_hoare`

`lh_wp` proves `LHL.WP.ProgramProvable spec prog` and `lh_hoare` proves
`LHL.Hoare.ProgramProvable spec prog`. ELPI builds the derivation, one clause per rule of LHL's
`WpD` or `HoareP` judgment, and infers every intermediate assertion by unification. A
**certificate** gives what unification cannot find: one invariant per loop and a contract per
called procedure. Lean elaborates the term and closes the residual goals (arithmetic, list facts),
and the kernel checks the result. ELPI and the tactics are untrusted.

A theorem holds of the program under LHL's semantics (LHL @1cd8c69). A failure shows nothing about
the program: the certificate or a tactic was too weak.

The same certificates serve `lh_vcgen` (`docs/vcgen.md`) and `lh_opsem` (`docs/opsem.md`).

```lean
import LHL.WP.WPHelpers     -- the arm's scope module first (#arm-imports)
import LambdaHoare.WP
import arrayMax             -- certs/arrayMax.lean

theorem arrayMax_wp_ok : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by
  lh_wp cert:=LambdaHoare.Certs.arrayMax.cert using
    first
    | (simp_all <;> omega)
    | grind
    | (refine ⟨fun v hv => ?_, by assumption⟩
       obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
       grind [List.getElem?_eq_getElem])
```

Syntax: `lh_wp (cert:=c)? (candidates:=cs)? (using tac)?`. `lh_hoare` takes the same arguments.
Options:

- `set_option trace.lh.proof true` reports, per procedure, the assertions that were inferred, the
  goals left to Lean and the tactic that closed each goal.
- `set_option lh.print_term true` prints the term that ELPI built.
- `set_option lh.errors.json true` gives failures as JSON.

## A worked certificate

`certs/arrayMax.lean`, LHL's own VCGen invariant for the one loop of `arrayMax`:

```lean
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [LHL.Vcgen.Examples.maxInv] })]
```

`#lh_cert_audit LambdaHoare.Certs.arrayMax.cert arrayMax` prints what the certificate gives and
what was inferred:

```
main: loops 1, invariants 1, cuts 0, contract ignored (the goal's spec), inferred: seq 3, conditional 1, leaf 5
intermediate assertions in the certificate: 0
```

## Loop invariants

An invariant is an `LHL.Vcgen.Inv := State → State → Prop` over the body's entry state `σ₀` and
the loop state `σ`. Invariants are matched to the procedure's loops in pre-order: the first
`WHILE` in the text gets `invs[0]`. A procedure needs exactly one invariant per loop. An extra
invariant is reported as unused, and a missing one is named by its loop.

The proof layer adds a frame to each invariant, as LHL's VCGen does. Every global, array and
local that the body never writes equals its value at entry. An invariant such as `maxInv` can
therefore omit `σ.glob = σ₀.glob`.

When a loop goal fails, the error names the rule `WpD.whileDo` or `HoareP.whileDo` and the
premise. `entry` means the invariant does not hold on entry, `body` that the body does not
restore it, and `exit` that it does not give the postcondition when the guard is false. The
error also names the loop (`main/while1`) and the certificate entry (`arrayMax.cert.main.invs[0]`).
A failure at `exit` usually means the invariant is too weak: add the fact that the postcondition
needs. A failure at `body` means the invariant is not inductive.

## Contracts

A procedure that is called needs an entry in the certificate. The entry's `spec` is an
`LHL.Contract` (`Contract.returning` or `Contract.void`), and calls are proved against that
contract, recursive calls included. A missing entry is named, together with the call
(`call<1>`, LHL's marker). `arity := false` is refused: λHoare contracts always carry the arity
check. The `spec` of `main` is not read, because the goal's spec is used; the
`lh.proof` trace says so.

## Cuts

λHoare certificates hold no cuts. A cut is an intermediate assertion at a conditional join, and
λHoare infers those. A certificate with `cuts := [some c]` is refused before any proof is built.
`cuts := [none]` is accepted.

The cost of inferring every assertion: with no cuts, a sequence of `n` conditionals leaves one
residual goal per path, `2^(n+1)` of them. The derivation itself stays linear.
`bench/results/M3.json` records `chain 3…7`.

## Candidates

`candidates:=cs` takes `cs : List (PName × List ProcAnn)`: several annotations per procedure, tried
in list order. Before Lean tries a combination, it is filtered:

- **by shape:** the number of invariants must equal the number of loops;
- **by execution:** the program is run from small entry states that the precondition admits
  (global scalars in `-2…3`; arrays of their declared size, at most 3, with entries in `-2…2`;
  fuel 64), using LHL's own `evalExpr`/`evalBExpr`. A decidable invariant that is false at a loop
  head it reaches rejects the combination, and the trace names the entry state.

Survivors are tried in Lean, at most `lh.maxCandidates` (64) of them. On success the tactic
reports the choice (`main: candidate 2 of 2`). When nothing works, the error lists each combination
with its first failure, together with the filter's domain and fuel. It says nothing about the
program.

## Residual goals

After the term is elaborated, the goals that remain are arithmetic and evaluation facts. Each goal
is normalized first: local definitions and `State`/`Exit` accessors are unfolded, `∧`/`∃`
hypotheses are split, and frame equations are rewritten. Then the method's fixed list is tried:

| Method | Fixed list |
|---|---|
| WP | `wp_eval_omega`, `omega`, `simp_all` |
| Hoare | `hoare_simp_omega`, `hoare_arith`, `omega`, `simp_all` |

The `using tac` hatch runs only on goals that the list leaves open, and its use is counted.
`arrayMax` (list membership), `factProg` (`factorial`'s equations) and `searchProg` need it;
`svSafe` and `clampProg` do not. The Hoare list uses nothing from `LHL.WP.WPHelpers`, which is
outside the hoare arm.

## Arm imports

`#lh_arm_check <arm> thm` repeats LHL's grading check C7 for `wp`, `hoare`, `vcgen` and `opsem`:
every constant of the proof must be in the arm's import scope and must not be forbidden
(`arms/<arm>.json`). Lean realizes some lemmas of a definition on demand (equation lemmas,
`congr_simp`, `congr_eq_<n>`, `hcongr_<n>`, `splitter`, `_simp_<n>`) in whichever module needs them
first, so a test file that imports several layers may find one in another layer's module. The arm
check counts such a lemma as its definition's, as `grade/LhlCheck.lean:166` does for equation
lemmas; a lemma realized for a proof of the same module (`thm._simp_1_2`) is the proof's own. Import
the arm's scope module first (`LHL.WP.WPHelpers`, `LHL.Hoare.HoareHelpers`), as a graded submission
does. LHL's own `lhl-check` (M5) wins any disagreement.
