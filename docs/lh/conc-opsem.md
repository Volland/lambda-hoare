# Concurrent refutation: `lh_conc_refute` and `#lh_conc_run`

`lh_conc_refute` proves `¬ LHL.Conc.CHolds spec prog` by finding one execution of LHL's concurrent
semantics (`concurrency/LHLConc/Semantics.lean`, trusted beside `Core.lean`) that faults or ends
outside the postcondition. ELPI searches; Lean checks. The theorem it closes is
`LHL.Conc.not_cholds_of_fault_mkCEntry` or `not_cholds_of_post_mkCEntry` (`LHLConc/Refute.lean`),
applied to a `Reach` chain with one `CStep` constructor per step, and the kernel replays it.

A search that finds nothing proves nothing. Its message says what it covered: the entry states, the
havoc values, the step and preemption bounds and the configurations explored. "Not refuted" is a
bounded statement and never means the program is correct.

## Running one schedule

`#lh_conc_run P (globals := …) (arrays := …) (havoc := …) (schedule := […]) (fuel := n)` prints
one execution step by step: the thread path (`l`, `r`, `rl`, …), the `CStep` constructor and its
evaluated arguments. A schedule entry names a thread path and a count (`"r38"`: 38 steps of the
right thread). Without a schedule the leftmost enabled thread runs. The printed state after
`parDone` shows each joined thread's locals and the parent's.

## How the search works

`elpi/lh_conc_search.elpi` explores executions depth-first from each entry state.

- **Entry states** come from M2's domain (`total |·| ≤ level` over the harvested integers), level
  by level, smallest first; array lengths come from their size expressions. Lean enumerates them
  and decides `pre` on each before any search runs: entries that fail it are counted and skipped.
- **Scheduling points.** Steps that touch only thread-local state (locals, never-written globals,
  `seq`, `frame`) run without a switch. Only shared steps may switch threads.
- **Preemption bound** `K`, tried `0, 1, …, preempt`: a switch away from a thread that could still
  step costs one preemption.
- **Segment** (`segment`, default 1): a thread whose code has no `assert` runs `segment` shared
  steps for free. Running on past them costs one preemption and starts a new segment; switching
  away once they are spent is free. Havoc steps do not count, threads that hold an `assert` are not
  limited, and the bound lifts when no other thread can step. This favours schedules where short
  bursts of one thread interleave with another thread's checks (the GC mutator against the
  collector). `segment := 0` turns it off.
- **Order.** Steps of a thread that holds an `assert` are tried first.
- **Visited map.** A configuration is keyed on the runtime term and state, with dead locals
  zeroed (a liveness analysis over the command), the last thread run and the segment count. A key
  seen again is not expanded twice.
- **Havoc** values are the first `havoc` values of the domain, non-negative first.

Every pruning rule can only lose executions, never invent one: whatever the search reports is
replayed by the kernel against `Semantics.lean`.

## Preconditions

The precondition must be decidable on a concrete state: `lh_conc_refute` synthesises
`Decidable (spec.pre σ)` before searching. If there is no instance it stops and names the `pre`;
no search is run. Bounded quantifiers (`∀ j, j < M → …`) are decidable as stated. Without a
decidable postcondition only faults are looked for, and the message says so.

## Reading a failed search

```
lh_conc_refute: no fault and no violated postcondition found
  goal:     …
  domain:   entries with total |·| ≤ 5 over ints […], array lengths from their size expressions
  havoc:    […]
  bounds:   fuel 400 steps, preemption bound 3, segment 1, budget 200000 configurations per search
  searched: N entry states (F filtered by pre), C configurations, E complete executions,
            B searches stopped by the budget, T s
Not refuted within these bounds. This does not mean the program is correct.
```

To search further: raise `preempt` (more context switches), `segment` (longer bursts), `level`
(larger entries), `havoc`, `fuel` or `budget`. `B > 0` means some searches stopped early; raise
`budget` before reading the result as exhaustive for its bounds. `timeout` (seconds) stops the
whole search: each per-entry search checks the clock every 32 configurations and stops at the
deadline, and the message then starts with `timeout after … s`.

## Giving a witness

When the search does not reach a known execution, give it:

```lean
theorem gcNoShade_not_ok : ¬ CHolds OnTheFlyGC.spec OnTheFlyGC.gcNoShade := by
  lh_conc_refute from (globals := [("M", 3), ("R", 2)]) (arrays := […])
    (havoc := [0, 0, 2, 1, 0, 0]) (schedule := ["r38", "l24", "r400"])
```

The options are those of `#lh_conc_run`, which is the tool to build the schedule with. No search
runs: the execution is replayed, refused unless its entry state satisfies `pre` and it faults or
ends outside `post`, and checked by the kernel exactly as a found one. A step that runs an
`atomic` or `await` body is proved goal by goal through `LambdaHoare.Conc.reach_of_step`
(`LambdaHoare/Conc/Witness.lean`), so the body is evaluated in a known state.

## Mirror disagreement

`lh_conc_refute: mirror disagreement` means ELPI produced an execution that Lean does not accept
against `Semantics.lean`; the `error:` line is the first elaboration error. The reference wins:
add the program to `tests/ConcDifferential.lean`, find the clause of `elpi/lh_conc.elpi` that
disagrees, fix it and keep the test as a regression.

## Options

| Option | Default | Meaning |
|---|---|---|
| `fuel` | 400 | most steps of one execution |
| `preempt` | 3 | highest preemption bound tried |
| `havoc` | 5 | havoc values tried |
| `budget` | 200000 | configurations one search (one entry, one bound) expands |
| `segment` | 1 | shared steps a thread without `assert` runs before running on costs a preemption (0: off) |
| `timeout` | 60 | wall-clock seconds |
| `level` | 5 | largest total absolute value of an entry state |
