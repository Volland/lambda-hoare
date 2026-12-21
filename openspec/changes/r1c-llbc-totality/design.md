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

### D-R1c.2 Loop-free fuel

The fuel of `exec?` bounds the nesting of the `exec` block. For a statement without `s_loop` and
`s_call`, that nesting is at most the statement's depth plus a constant, which
`exec?_loopfree_total` states.

## Risks / Trade-offs

- **Helper fuel.** Helpers start with a constant fuel (100000). The totality proof must show that
  their derivations stay below it for the values in scope, or the constant must become a function
  of the input size.
