## Context

R1b gives every judgment reachable from `exec` a uniqueness theorem and a generated
proof-carrying interpreter, `ExecFn.lean`. Totality is the converse: for the expression
judgments, every well-formed input has some derivation.

## Goals / Non-Goals

**Goals:**
- `exec?_loopfree_total`.
- Totality of `eval_operand`, `eval_rvalue`, `read_place` and `write_place`.
- A mutation test that shows a missing fault rule is caught.

**Non-Goals:** no change to the signature or the statement file. lean-elpi's `#total` needs
declarations inside the signature, so it is used only if that does not change the trusted export.

## Decisions

### D-R1c.1 Totality by induction over the inputs

Each totality theorem is by induction on the input value or statement. The case analysis follows
the clause heads that the mode analysis of `scripts/gen-exec-facts.py` already computes. Where a
family has a catch-all fault clause, the theorem names it.

### D-R1c.2 Loop-free fuel: depth plus state size

R1b's interpreter runs helper judgments on a fixed fuel of 100000, so for a large enough state
`exec?` returns `none` whatever its fuel, and a depth-only bound is false. The owner chose
(2026-12-18) to give helpers the same fuel as `exec?` and to bound it by the statement's depth
and the state's size. `gen-exec-facts.py` drops the constant; `exec?_loopfree_total` names the
bound.

## Risks / Trade-offs

- **Bound on helper derivations.** The proof must bound each helper's derivation height by the
  size of its inputs (bit strings, value trees, frames); arithmetic over bit strings is the
  longest.
