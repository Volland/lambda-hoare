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

Taken when applied (2026-12-17). The profile showed the visited key's liveness canonicalisation at
70 ms of about 100 ms per configuration: it recomputed each `while tt` fixpoint, which does not
depend on the live-out set. It is now computed once per loop at setup (21 ms). From the known
`gcNoShade` entry, the search still expands about one configuration per 1.4 s: the candidates (a
seeded random-schedule phase, fuel deepening, guided entry states, partial-order reduction) cannot
close three to four orders of magnitude on lean-elpi. By the owner's decision, the scenarios were
amended to the measured speedup, and unaided discovery is deferred (decisions#Interleaving search
scoped to a measured speedup).

## Risks / Trade-offs

- A random phase finds bugs without bounding what it missed: its report must still say "not
  refuted within these bounds" and name the seed and the number of runs.
