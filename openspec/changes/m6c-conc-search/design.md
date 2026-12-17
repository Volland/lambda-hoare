## Context

M6's search is a depth-first walk over interleavings with a visited map, preemption bounding and
a shared-step segment (decisions#Preemption-bounded interleaving search). Measured on lean-elpi
(2026-12-17): about 19 ms per configuration, linear in the number of configurations. The known
`gcNoShade` witness has 141 steps from an entry state of size 7; the `gcSW` witness has 349 steps
from one of size 11 and puts a whole collector cycle between the mutator's two atomic blocks.

## Goals / Non-Goals

**Goals:** find both GC witnesses unaided within `lake test`'s time; keep every result a kernel
check of a `Reach` derivation; keep "not refuted" bounded and reported as such.

**Non-Goals:** proving the GC correct (M6b); changing `LHLConc`'s semantics.

## Decisions

To be taken when the change is applied; candidates: a seeded random-schedule phase (reproducible,
the seed in the message), fuel deepening, guided entry states (the smallest graphs where a
reachable node has one incoming edge), partial-order reduction.

## Risks / Trade-offs

- A random phase finds bugs without bounding what it missed: its report must still say "not
  refuted within these bounds" and name the seed and the number of runs.
