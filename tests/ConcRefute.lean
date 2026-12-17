import LambdaHoare
import LHLConc.Examples.RacyCounter
import LHLConc.Bench.ParallelQuickSort
import LHLConc.Programs.OnTheFlyGC

/-! `lh_conc_refute`: kernel-checked refutations of `CHolds`, and bounded searches that find
nothing. A found refutation is a theorem; a failed search is a bounded statement, never a proof
of correctness. -/

namespace LambdaHoare.Test.Conc
open LHL LHL.Conc

-- @tg: verifies:: [[openspec:lh-conc#Concurrent refutation#Lost update in RacyCounter]]
/--
info: lh_conc_refute: postcondition violated after 10 steps, preemption bound 0
  entry:    x = 0
  schedule: par L.seq R.seq L.lassign_ok L.seqDone R.lassign_ok R.seqDone L.gassign_ok R.gassign_ok parDone
-/
#guard_msgs (substring := true) in
theorem racy : ¬ CHolds Examples.RacyCounter.spec Examples.RacyCounter.program := by
  lh_conc_refute

/-! ## Parallel quicksort -/

/-- A test-only mutant: the right thread sorts the whole array, `[0, n - 1]`, instead of
    `[p + 1, n - 1]`, so both threads write the left part. Run alone, either order sorts. -/
def pqsOverlap : CProgram :=
  open Programs.ParallelQuickSort in
  { program with
    main := CWHEN (0 <? G "n" - 1)
      (CMD ("p" ::= CALL "partition" [0, G "n" - 1]) ;;; left ∥ CMD (CALL "quicksort" [0, G "n" - 1])) }

-- @tg: verifies:: [[openspec:lh-conc#Concurrent refutation#Quicksort with overlapping ranges]]
-- @tg: verifies:: [[openspec:lh-conc#Measured interleaving search#Memoised liveness keeps the search's results]]
set_option maxHeartbeats 4000000 in
/--
info: lh_conc_refute: postcondition violated after 241 steps, preemption bound 0
  entry:    n = 3, a = [0, -1, 0]
-/
#guard_msgs (substring := true) in
theorem pqsOverlap_not_ok : ¬ CHolds Programs.ParallelQuickSort.spec pqsOverlap := by
  lh_conc_refute

-- @tg: verifies:: [[openspec:lh-conc#Bounded interleaving search#Nothing found for parallelQuickSort]]
/--
error: lh_conc_refute: no fault and no violated postcondition found
  goal:     Not (LHL.Conc.CHolds LHL.Conc.Programs.ParallelQuickSort.spec LHL.Conc.Programs.ParallelQuickSort.program)
  domain:   entries with total |·| ≤ 5 over ints {-3, …, 3}, array lengths from their size expressions (0..4 when read from a global)
-/
#guard_msgs (substring := true) in
example : ¬ CHolds Programs.ParallelQuickSort.spec Programs.ParallelQuickSort.program := by
  lh_conc_refute

/-! ## Preconditions the search cannot decide -/

/-- `x` is even: an existential over all integers, with no `Decidable` instance. -/
def evenSpec : CSpec where
  pre := fun σ => ∃ k : Int, σ.gv ⟨"x"⟩ = 2 * k
  post := fun _ _ => True

-- @tg: verifies:: [[openspec:lh-conc#Bounded interleaving search#Undecidable precondition refused]]
/--
error: lh_conc_refute: precondition is not decidable: no Decidable instance for
  pre:  ∃ k, σ.gv { name := "x" } = 2 * k
  no search was run (docs/lh/conc-opsem.md#preconditions)
-/
#guard_msgs in
example : ¬ CHolds evenSpec Examples.RacyCounter.program := by
  lh_conc_refute

-- The left thread runs to the end before the right one starts: `x` goes from 0 to 2, inside post.
-- @tg: verifies:: [[openspec:lh-conc#Concurrent refutation#Given witness refused]]
/--
error: lh_conc_refute: the given execution ends without a fault and inside post
  entry:    x = 0
-/
#guard_msgs (substring := true) in
example : ¬ CHolds Examples.RacyCounter.spec Examples.RacyCounter.program := by
  lh_conc_refute from (globals := [("x", 0)])

/-! ## On-the-fly garbage collection: the unsafe mutators, from given witnesses

The search does not reach these executions within its default bounds (each needs an entry state
of size 7 or more and a long schedule), so the witness is given and the kernel checks it
(design: decisions#Concurrency witnesses replayed as Reach derivations). -/

-- @tg: verifies:: [[openspec:lh-conc#Concurrent refutation#GC mutator that never shades]]
/--
info: lh_conc_refute: fault assertionFailed (witness given) after 141 steps, preemption bound 0
  entry:    M = 3, R = 2, left = [0, 2, 0], right = [0, 0, 0], col = [0, 0, 0], mreach = [0, 0, 0], creach = [0, 0, 0]
-/
#guard_msgs (substring := true) in
theorem gcNoShade_not_ok : ¬ CHolds Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcNoShade := by
  lh_conc_refute from (globals := [("M", 3), ("R", 2)])
    (arrays := [("left", [0, 2, 0]), ("right", [0, 0, 0]), ("col", [0, 0, 0]),
                ("mreach", [0, 0, 0]), ("creach", [0, 0, 0])])
    (havoc := [0, 0, 2, 1, 0, 0]) (schedule := ["r38", "l24", "r400"])

-- The mutator shades node 3 (first atomic block), the collector runs a whole cycle and starts the
-- next, scanning node 0; the mutator then points 0.left at 3 without shading it (second block)
-- and removes 3's other incoming edge; the collector appends the reachable, white node 3.
-- @tg: verifies:: [[openspec:lh-conc#Concurrent refutation#Stenning and Woodger's split]]
/--
info: lh_conc_refute: fault assertionFailed (witness given) after 349 steps, preemption bound 0
  entry:    M = 4, R = 2, left = [0, 0, 3, 0], right = [2, 0, 0, 0], col = [0, 0, 0, 0], mreach = [0, 0, 0, 0], creach = [0, 0, 0, 0]
-/
#guard_msgs (substring := true) in
theorem gcSW_not_ok : ¬ CHolds Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcSW := by
  lh_conc_refute from (globals := [("M", 4), ("R", 2)])
    (arrays := [("left", [0, 0, 3, 0]), ("right", [2, 0, 0, 0]), ("col", [0, 0, 0, 0]),
                ("mreach", [0, 0, 0, 0]), ("creach", [0, 0, 0, 0])])
    (havoc := [0, 0, 3, 2, 0, 0]) (schedule := ["l13", "r205", "l16", "r3000"]) (fuel := 3000)

-- @tg: verifies:: [[openspec:lh-conc#Bounded interleaving search#Nothing found for gcCoarse]]
/--
error: lh_conc_refute: timeout after 30 s
  goal:     Not (LHL.Conc.CHolds LHL.Conc.Programs.OnTheFlyGC.spec LHL.Conc.Programs.OnTheFlyGC.gcCoarse)
-/
#guard_msgs (substring := true) in
example : ¬ CHolds Programs.OnTheFlyGC.spec Programs.OnTheFlyGC.gcCoarse := by
  lh_conc_refute (timeout := 30) (preempt := 3)

end LambdaHoare.Test.Conc
