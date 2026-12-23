## Context

R1 (archived 2026-12-17) exports the LLBC signature as 280 inductive types, 218 of them judgments,
in strongly connected groups. Spike S6 measured blind inversion over an export as slow: 6.4 s for
a five-line program. These proofs therefore cannot rely on blind `cases`.

## Goals / Non-Goals

**Goals:**
- Prove `exec_deterministic`: two derivations from the same inputs reach the same outcome.
- Define `exec?` and prove it sound.
- Prove the two positive statement theorems of R1's spec.

**Non-Goals:** no change to the signature or the statement file. A proof that needs one stops
and asks the owner.

## Decisions

### D-R1b.1 Uniqueness by mutual recursion over the export's recursors

`exec_deterministic` rests on one uniqueness theorem per judgment family: the output indices are
fixed by the input indices. Input and output positions come from a groundness mode analysis of
the signature (`scripts/gen-exec-facts.py`): start from `exec`'s inputs, propagate through the
premises in search order ([[decisions#LF premises are written in search order]]), and widen an
input to an output only when the family stays well-moded and its clause heads are pairwise
non-unifiable on the remaining inputs. 224 families are moded; 203 have outputs.

Each strongly connected block gets one theorem, proved by the block's recursors (`det_rec`)
with a generated motive; the minor premises are closed by `det_tac`, which inverts the second
derivation, applies the induction hypotheses and the families' `det` lemmas, and closes
refuted cases with a short list of forward lemmas about numbers and bits
(`DetFacts.lean`). Structural recursion through `cases` was tried first and failed in the
kernel; the recursors avoid it.

**Rejected:** a single `cases`-driven tactic over a concrete derivation, which is too slow per
S6; and proofs by hand of all 218 families.

### D-R1b.2 `exec?` is a generated proof-carrying interpreter

`gen-exec-facts.py` also writes `ExecFn.lean`: for each moded family `J`, a function
`J? fuel ins` that tries `J`'s clauses in order and returns the outputs together with the
derivation. `exec? n F s st` drops the derivation, and `exec?_sound` is immediate: the derivation
is checked by Lean's type checker when `ExecFn.lean` is built. Fuel bounds the nesting of the
`exec` block (statements, loop iterations, calls); helpers called from it start with a constant
(100000) far above the height their derivations reach.

### D-R1b.3 Totality moves to R1c

The owner chose (2026-12-18) to move `exec?_loopfree_total`, the totality of the expression
judgments and the missing-fault-rule mutation test into a new change, R1c, so R1b archives what
is proved.

### D-R1b.4 push2's precondition admits `u32` elements only

With any `Val` as element, `push2` can fault: with the element `v_mloan 0` (or `v_mloan 1`) the
run ends in `co_fault f_stuck` under a `TraceOk` trace, a counterexample found with ELPI. The owner chose (2026-12-18) the
precondition of a `Vec<u32>`; the counterexample is kept as a regression note in
`rust/tests/Semantics.lean`.

## Risks / Trade-offs

- **Elaboration cost of the mutual theorems.** Mitigation: follow the SCC grouping of the export
  and measure each group.
- **Families that are not functional.** Mitigation: a family whose rules overlap on the same
  inputs gets a determinism lemma restricted to its reachable inputs, recorded here, or is
  reported to the owner.
