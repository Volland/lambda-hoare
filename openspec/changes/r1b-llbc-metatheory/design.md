## Context

R1 (archived 2026-12-17) exports the LLBC signature as 280 inductive types, 218 of them judgments,
in strongly connected groups. Spike S6 measured blind inversion over an export as slow: 6.4 s for
a five-line program. These proofs therefore cannot rely on blind `cases`.

## Goals / Non-Goals

**Goals:**
- Prove `exec_deterministic`: two derivations from the same inputs reach the same outcome.
- Define `exec?` and prove it sound, and total on loop-free code without calls.
- Prove totality of the expression judgments.
- Prove the two positive statement theorems of R1's spec.

**Non-Goals:** no change to the signature or the statement file. A proof that needs one stops
and asks the owner.

## Decisions

### D-R1b.1 Uniqueness by mutual structural recursion

`exec_deterministic` is one theorem per judgment family: uniqueness of the output indices given
the input indices. The theorems recurse over the first derivation in mutual structural
recursion, inverting the second derivation one constructor at a time. Input and output positions
are read from the clauses' search order ([[decisions#LF premises are written in search order]]).

A script, `scripts/gen-exec-facts.py`, generates the statements and the case skeletons from the
signature. The proofs are generated where they follow the pattern and written by hand where they
do not.

**Rejected:** a single `cases`-driven tactic over a concrete derivation, which is too slow per
S6; and proofs by hand of all 218 families.

### D-R1b.2 `exec?` mirrors the clauses

`exec? fuel F s st` is a structural function with one match arm per `exec` clause. Fuel counts
loop iterations and calls. `exec?_sound` is by induction on fuel.

## Risks / Trade-offs

- **Elaboration cost of the mutual theorems.** Mitigation: follow the SCC grouping of the export
  and measure each group.
- **Families that are not functional.** Mitigation: a family whose rules overlap on the same
  inputs gets a determinism lemma restricted to its reachable inputs, recorded here, or is
  reported to the owner.
