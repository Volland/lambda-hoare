---
type: Concept
openspec: [lh-conc]
---
# Concurrency

Bug finding over interleavings of LHLConc, the concurrent language of LHL, with kernel-checked refutations, and rely-guarantee proofs from certificates.

The trusted semantics is LHL's `Core.lean` plus LHLConc's `Syntax.lean` and `Semantics.lean` at the same pin. The mirror, the search and the tactic are untrusted: an execution becomes a theorem only after the kernel replays it.

## Step mirror

`elpi/lh_conc.elpi` has one clause per constructor of `LHL.Conc.CStep` (44), each headed `% CStep.<ctor> — Semantics.lean:L<n>`, over first-order runtime terms `rt.src`, `rt.seq`, `rt.ret`, `rt.frame` and `rt.par`.

- defines:: [[openspec:lh-conc#Interleaving step mirror]]

Atomic and `await` bodies run through the sequential big-step mirror (`elpi/lh_bigstep.elpi`) in one step, as `CStep.atomic` runs them through `BigStep`. `scripts/check-mirror.py --conc` checks the clause headers against the constructors. Against the sequential reference, `tests/ConcDifferential.lean` runs every LHL example and the 200 generated programs through the step mirror and compares the outcome with `LHL.Interp.run`.

## One schedule

`#lh_conc_run P (globals := …) (arrays := …) (havoc := …) (schedule := […])` prints one execution step by step: the thread path, the `CStep` constructor and its evaluated arguments, and the locals of each joined thread.

- defines:: [[openspec:lh-conc#Interleaving step mirror]]

A schedule entry names a thread path and a count, such as `"r38"` for 38 steps of the right thread. Without a schedule the leftmost enabled thread runs. It is how a reported witness, or a hand-written one, is replayed and read.

## Search

`elpi/lh_conc_search.elpi` explores executions depth-first per entry state, under a step fuel, a preemption bound tried `0 … preempt`, a segment bound and a per-search configuration budget.

- defines:: [[openspec:lh-conc#Bounded interleaving search]]

Steps on thread-local state (locals, globals no thread writes, `seq`, frames) are taken at once without branching. A switch away from a thread that could still step costs one preemption. A thread without `assert` runs `segment` shared steps (default 1) for free; running on past them costs one preemption, switching away once they are spent is free, and the bound lifts when no other thread can step. Steps of a thread holding an `assert` are tried first. Lean enumerates entry states and decides `pre` before any search, and each search stops at the tactic's deadline. The visited map keys a configuration on the runtime term and state with dead locals zeroed (inside a procedure frame every local is kept), the last thread and its segment count. Successors are enumerated structurally rather than with `findall`, whose cost in lean-elpi grows with the bindings a query has made. Every pruning rule can only hide an execution, never invent one.

## Refutation

`lh_conc_refute` takes an execution from the search or a given one (`lh_conc_refute from`), decides `pre` and `post` in Lean, and closes the goal with a `not_cholds_of_*_mkCEntry` lemma on an explicit `Reach` chain.

- defines:: [[openspec:lh-conc#Concurrent refutation]]

Each step is one `CStep` constructor with `rfl` evaluation premises and explicit values. The fault kind is given rather than left to unification, and the decidable `pre`/`post` goals are closed by `decide +kernel` under a raised `maxRecDepth`, since after a long run the final state is a deep term. A step that runs an atomic body goes goal by goal through `reach_of_step`, so the body is evaluated in a known state. A search that finds nothing reports its domain and bounds and says that "not refuted" does not mean correct (`docs/lh/conc-opsem.md`).

## Rely-guarantee proofs

`lh_rg` proves `LHL.Conc.RG.ProgramProvable` from an `RGCert`: ELPI writes the script that applies `Triple.*` rules backwards, node by node, and Lean runs it.

- defines:: [[openspec:lh-conc#Rely-guarantee proof terms]]
- defines:: [[openspec:lh-conc#Rely-guarantee certificate]]
Annotations are put in place by the term elaborator `rg_ann%`. The closer and the derived rules live in `LambdaHoare/Region/ConcRG.lean`, which the export copies into every region, so a graded proof runs the same code. A goal the closer leaves stops the proof at its node, naming the rule, the node's pre-order index and the certificate field (`docs/lh/conc-rg.md`). `lh_rg_export` writes the conc-rg task region, and `bench/run_lhl_tasks.py conc` grades it with LHL's grader, for [[openspec:lh-conc#Concurrent benchmark proofs]]. The choices are [[decisions#RG certificates as a λHoare Lean structure]] and [[decisions#Atomic bodies proved by WP derivations]].

