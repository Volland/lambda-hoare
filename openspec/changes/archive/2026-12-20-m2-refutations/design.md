## Context

[[decisions#Refutation search with harvested constants]] fixes the search: its domain, the order of candidates, fuel up to 10,000 under a 10-second limit, precondition handling, and a failure message that reports the domain and fuel and never claims correctness. This design builds that search on the M1 execution layer and closes each find with LHL's own refutation lemma.

What the sources fix (pinned LHL `1cd8c69`):

- `LHL.Interp.not_holds_of_runRefutes` (`LHL/Interp/Sound.lean:345`) takes `hmain : findProc prog.procs prog.main = some proc`, `hentry : IsEntryState prog σ₀`, `hpre : s.pre σ₀`, `hbad : ∀ e, bad e = true → ¬ s.post σ₀ e` and `h : runRefutes (run n prog.table proc.body σ₀ hs) bad = true`. HANDOVER §8 calls it `LHL.not_holds_of_runRefutes`. Its real namespace is `LHL.Interp`.
- Meta's refutations close `h` by `decide` and prove `hentry` by `⟨_, _, rfl, fun ga => …⟩` with a case split on the declared arrays (`LHL/Examples/WP.lean:365–398`, `refs/textbook/opsem/arrayMaxA.lean`).
- Every arm's scope imports `LHL.Interp.Sound` but not `LHL.Interp.Entry`. So `mkEntry`, `isEntryState_mkEntry` and `not_holds_of_runMain` cannot appear in a benchmark refutation (`docs/arms/wp.md`, "Refutations"). The forbidden constants of `arms/*.json` do not apply to refutations. The import closure does.
- Some Textbook postconditions are not decidable as written. `KadaneB` uses `IsMaxSlice` with an unbounded `∃ i l` (`LHL/Bench/Textbook/KadaneB.lean`).

## Goals / Non-Goals

**Goals:** the D6 search exactly as decided; minimal counterexamples; proof terms that splice into any arm's `_not_ok` template unchanged; failure reports an agent can act on; 4 + 23 refutations, axiom-clean.

**Non-Goals:** refuting `ProcHolds`; symbolic or SMT-style search; any reading of an empty search as evidence of correctness; splicing and grading (M5).

## Decisions

### The D6 search, as written

The domain, the order by total absolute value, fuel deepening to 10,000, the 10-second limit, pre filtering in ELPI then Lean `decide` then refusal, and the failure message all follow [[decisions#Refutation search with harvested constants]] without change.

- motivated_by:: [[glossary#Refutation]]

### Amendment to D6: four points the decision leaves open (proposed)

(1) **Weight and ties.** Array lengths are not part of the total absolute value. Candidates with equal total are ordered by total array length (shorter first), then by global scalars, then arrays, then havoc choices, each in declaration order, comparing `0 < 1 < -1 < 2 < -2 …`. Output is then deterministic.
(2) **Sizes fixed by the program.** "Array lengths `0..4`" applies where a length is free: a global input that a size expression reads takes only values whose size lands in `0..4`, and values below 0 give length 0 as `IsEntryState` says. A size the program fixes (e.g. a literal `8` in an SVD task) is kept, and its elements range over the domain.
(3) **Fuel** is `run`'s fuel argument `n`. That is the derivation height, not a step count. Per candidate it deepens `100 → 1,000 → 10,000`, stopping at the first level where the run completes; a configured `fuel := N` caps every level at `N`. The emitted `n` is that level, as the spec says.
(4) **Spec constants** are the integer literals of `pre` and `post` after unfolding with `lean.whnf` and the spec's own definitions. Literals behind opaque definitions are not harvested.

Rejected for (2): extending lengths to the fixed size's neighbours, which would blow up SVD candidates for no evidence of benefit.

### Refutation terms with an explicit entry state (new decision, proposed)

The term is always `LHL.Interp.not_holds_of_runRefutes` with σ₀ written as `⟨⟨upd … , upd …⟩, fun _ => 0⟩`. Its `IsEntryState` proof is generated per declared array, as in Meta's references. Rejected: `LHL.Interp.not_holds_of_runMain` with `mkEntry`, which is shorter (`hentry` by `isEntryState_mkEntry` and `rfl` on `sizesArrayFree`) but lives in `LHL.Interp.Entry`, outside every arm's scope. Rejected: λHoare helper lemmas, because they would not exist in Meta's task files. Rejected: explicit `BigStep` derivations (S3 fallback), because they are not needed while `decide` is fast enough.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[constraints#LHL is the only trusted semantics]]

### Postcondition witness by decided negation (new decision, proposed)

For a normal exit, `bad := fun e => !decide (P e)`, where `P e` is the unfolded `S.post σ₀ e` and its `Decidable` instance is synthesized after unfolding. `hbad` is then `fun e h => of_decide_eq_false (by simpa using h)`. If no instance exists, tier 2 uses an observation `bad` (the concrete values of the components `post` reads, as Meta's `arrayMaxA` reference does) with `hbad` by `simp [spec defs]` and `omega`/`decide`. Tier 3 hands the open goal to the user (`lh_refute using tac`). Rejected: always the observation form, which needs a `simp`/`omega` proof even where `decide` suffices. Rejected: asking for `Decidable` on `Spec`, which would change LHL's statements.

```mermaid
sequenceDiagram
  participant L as Lean (lh_refute)
  participant E as ELPI (lh_search)
  participant K as Lean kernel
  L->>E: reflect P, unfold S.pre / S.post, harvest constants
  E->>E: domain D (D6), candidates by total |·|
  loop each candidate σ₀, havoc oracle hs
    E->>E: pre σ₀ (ELPI eval, else ask Lean decide)
    E->>E: lh.run n (fuel 100 → 1,000 → 10,000)
    alt fault or bad exit
      E-->>L: σ₀, hs, n, fault kind or exit observation
    end
  end
  E-->>L: nothing found: domain, counts, fuel, time
  L->>L: build bad / hbad (tier 1, 2 or 3), hentry, hpre
  L->>K: not_holds_of_runRefutes … (by decide)
  K-->>L: accepted, or mirror disagreement reported
```

## Representative clause and the term it emits

The search runs M1's `lh.run` with M1's havoc hook filled by a hypothetical clause that ranges over the domain within the remaining absolute-value budget:

```elpi
% search: one candidate under a total-|·| budget; havoc values from the D6 domain
lh.search.try P Dom Budget N Sigma0 (found Sigma0 Hs N Out) :-
  lh.prog.main P Body, lh.prog.table P F,
  (pi b v b1 av\ lh.havoc.choose (enum b) v (enum b1) :-
       std.mem Dom v, av is abs v, b1 is b - av, b1 >= 0) =>
    lh.run N F Body Sigma0 (enum Budget) Out _Deriv,
  lh.refutes Out, lh.used-oracle Out Hs.
```

For `LHL.Examples.svBug` the search finds `Hs = [99]` from the all-zero entry. `lh_refute` emits, up to the fuel value, the same term Meta wrote by hand for `[50]` (`LHL/Examples/WP.lean:365–369`):

```lean
LHL.Interp.not_holds_of_runRefutes (n := 100) (hs := [99])
  (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩) (bad := fun _ => false)
  rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h) (by decide)
```

ELPI builds the term with `{{ }}` and antiquotations (`lp:{{Hs}}`), and checks it with `lean.infer` against the goal before Lean elaborates the `by decide` leaf.

> **Amended when applied (2026-12-20).** In lean-elpi 0.4.6, `lean.elab` inside ELPI logs an elaboration error and still succeeds, so a check in ELPI proves nothing. ELPI reports the counterexample and the parts of the term as Lean source; Lean elaborates each witness tier against the goal (`withoutErrToSorry`, message log restored) and the run is replayed by `decide +kernel`. The havoc hook above is replaced by explicit oracle lists replayed by M1's oracle-mode `run`. See [[decisions#Refutation terms elaborated from source, checked in Lean]] and [[decisions#Refutation search details]] in `tg.md/decisions.md`.

## Agent-facing design

An LLM writes nothing for most refutations. It writes a tactic only in tier 3, for the `hbad` goal of an undecidable postcondition, and the error gives it exactly that goal. Every failure has one format:

```
lh_refute: no counterexample found
  rule:     search (decisions#Refutation search with harvested constants)
  goal:     ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svSafe
  domain:   ints {-3..3} ∪ {99, 100, 101, 199, 200, 201}; array lengths 0..4
  searched: 13 candidates (0 filtered by pre, 8 blocked by assume, 0 out of fuel), fuel ≤ 10000, 0.2 s
  doc:      tg.md/architecture/refutations.md#Reading a failed search
This does not mean the program is correct.
```

The other heads are `precondition is not decidable`, `postcondition witness needs a proof (tier 3)` (with the counterexample and the open goal), `mirror disagreement`, and `timeout`. `lh_refute?` prints the term as Lean text for task templates (M5 reuses it). `tests/RefuteTextbook/*.lean` splits the tasks into files of at most six tasks each, so each file checks alone in seconds.

## Risks / Trade-offs

- **Kernel `decide` on long runs is slow** (deep loops, arrays of 16+) → S3's numbers size the fuel schedule. The minimal-first order keeps arrays short. A per-theorem `maxHeartbeats` raise is allowed with a comment.
- **Candidate explosion** with many inputs or havocs → the total-absolute-value budget bounds each layer, the 10-second limit stops the search, and the report says how far it got.
- **Some of the 23 need tier 3** (`kadaneB`-like specs) → each such task keeps a short `using` tactic in `tests/RefuteTextbook/*.lean`, counted separately in `M2.json` as `witness_tier: 3`. The paper reports them as partially manual.
- **Harvesting misses a needed constant** (behind an opaque definition) → the trace lists harvested constants so the miss is visible. Widening the domain is a decision amendment, not a silent tweak.
- **ELPI mirror bug yields a false find** → the kernel replay rejects it, and the "mirror disagreement" error adds a regression test to M1's suite.

**Measurements** in `bench/results/M2.json` (sorted keys), per task: counterexample, total absolute value, candidates tried and filtered, fuel emitted, witness tier, search wall ms, kernel check wall ms and heartbeats. Totals: `examples 4/4`, `textbook_not_ok 23/23`, and `svd_not_ok k/20` (measured, not required).

## Spike outcomes (M0)

- D5 is confirmed ([[decisions#Refutations by kernel decide confirmed by S3]]): close `runRefutes … = true` with `decide +kernel` (10–28 ms on `arrayMaxBuggy` up to length 16). Fuel above the run's need is free; fuel below it makes all tactics fail, so take the fuel from the search's own run plus a margin.
- Inside benchmark task files only `LHL.Core` and `LHL.Interp.Sound` are in scope ([[constraints#Benchmark refutations see only Core and Interp.Sound]]): build `IsEntryState` directly, as `LHL/Examples/WP.lean:374` does.
