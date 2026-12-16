## Context

LHLConc (`concurrency/LHLConc`, Lake library `LHLConc`, not a default target of LHL's `lakefile.toml`) adds to LHL's sequential language:

- **Syntax** (`Syntax.lean`, trusted): `BCmd` (the basic commands, `LHL.Cmd`'s leaves under the same names), `CCmd` (`basic`, `seq`, `ite`, `whileDo`, `par`, `atomic (c : Cmd)`, `await (b : BExpr) (c : Cmd)`, `Syntax.lean:97`), `Cmd.toC`, `CProgram` (`ints`, `arrays`, `procs`, `locals`, `main`), `CSpec` (`pre : Assn`, `post : State → State → Prop`).
- **Semantics** (`Semantics.lean`, trusted): runtime terms `Rt` (`src`, `seq`, `ret`, `frame dst ℓ r`, `par ℓ₁ r₁ ℓ₂ r₂`, `:73`), `StepRes` (`next r σ` | `fault k`), `inductive CStep (F : ProcTable) : Rt → State → StepRes → Prop` with 44 constructors (`:137`), `Reach` (`done`, `step`, `fault`, `:300`), `CSafe`, `CProgram.IsEntryState`, `CHolds` (`:339`). Atomic blocks and `await` run their body by `BigStep` in one step (`CStep.atomic`, `:252`).
- **Refutation helpers** (`Refute.lean`, untrusted): `mkCEntry`, `isEntryState_mkCEntry`, `not_cholds_of_fault`, `not_cholds_of_post`, and the `_mkCEntry` forms (`:78`, `:86`). Its doc comment (`:25–35`) shows the expected term: a `Reach` chain `.step .par (.step (.parRight (.gassign_ok (v := 2) rfl)) …)`.
- **RG logic** (`RG/`, untrusted, rules as theorems, "there is no inductive judgement", `RG/Rules.lean:15`): `Triple F Γ Rl Gu P C Q R` (`RG/Triple.lean:171`) is a `def` over `SafeN`; rules `Triple.seq` (`RG/Rules.lean:118`), `Triple.ite` (`:128`), `Triple.whileDo` (`:161`), `Triple.lassign` … `Triple.retv`, `Triple.atomic` (`:486`), `Triple.await` (`:497`), `Triple.frame` (`:513`), `Triple.par` (`RG/Par.lean:102`), `Triple.call`/`lcall` (`RG/Call.lean:198`, `:210`); `ProgramProvable` (`RG/Program.lean:44`) existentially packs `Gh`, `Γ : RGTable Gh`, `Rl Gu : Act Gh`, `Pm : State → GAssn Gh`; `AtomicPost.of_wp` (`RG/Program.lean:62`) turns a WP derivation of an atomic body into its premise.
- **Targets**: `LHL.Conc.Programs.ParallelQuickSort.program`/`spec` (`Bench/ParallelQuickSort.lean:105`, `:114`; procedures `partition` and `quicksort`, `main := CWHEN (0 <? n - 1) (p := partition(0, n - 1) ;;; left ∥ right)`), `LHL.Conc.Programs.OnTheFlyGC.gcCoarse`/`spec` (`Bench/OnTheFlyGC.lean:212`, `:229`; safety only, post `True`, pre `2 ≤ R ≤ M` and well-formed edges and colours). Unsafe variants `gcSW`, `gcNoShade` (`Programs/OnTheFlyGC.lean:81–82`), and `Examples/RacyCounter.lean` (lost update, refuted by hand as `racyInc_not_holds`).
- **Arms**: `arms/conc-opsem.json` (scope `LHLConc.Scope.Opsem`, statement `LHL.Conc.CHolds`), `arms/conc-rg.json` (scope `LHLConc.Scope.RG`, statement `LHL.Conc.RG.ProgramProvable`, forbids `LHL.Conc.CStep`, `Reach`, `CSafe`, `RG.SafeN`, `RG.StepSafe`, `RG.ValidN`, `LHL.BigStep`, `LHL.Safe`, `LHL.ExactContracts`). Tasks `tasks/blogpost/conc-*/{parallelQuickSort,gcCoarse,gcFine}.lean` offer `_ok` only.

## Goals / Non-Goals

**Goals:** find concurrency bugs as kernel-checked `¬ CHolds`; build `RG.ProgramProvable` terms for `parallelQuickSort` and `gcCoarse` from certificates, graded by `lhl-check` in the `conc-rg` arm; measure how much of Meta's RG proofs the certificate replaces.

**Non-Goals:** positive conc-opsem proofs; `gcFine` (stretch); liveness; a concurrent interpreter in Lean.

## Decisions

### D-M6-1 Preemption-bounded interleaving search (new)

`lh.conc.search` explores schedules depth-first with iterative deepening on the number of preemptions (a switch away from a thread that could still step), bound 0, 1, 2, … up to a configured maximum (default 3), and on total steps (fuel). Only steps that read or write shared state (globals, arrays, entering `atomic`/`await`) are scheduling points; steps on locals only (`lassign` whose expression reads no global or array, `seq`, `seqDone`, `frame*`) run without switching, since they commute with every other thread's step. Entry states and `havoc` values come from the M2 domain (*Refutation search with harvested constants*), smallest first; array lengths come from the program's size expressions over the chosen globals.

- Rejected: full interleaving enumeration — exponential in GC's loops even with `M = 3`. Rejected: dynamic partial-order reduction — sound pruning needs a dependency analysis we would have to trust for completeness claims; preemption bounding is simpler, and any pruning error only loses bugs, never invents them, because every witness is replayed by the kernel. Rejected: random scheduling — not reproducible, no "nothing found within bound" statement.
- motivated_by [[decisions#Refutation search with harvested constants]]; motivated_by [[glossary#Refutation]].

### D-M6-2 Concurrency witnesses replayed as Reach derivations (new)

A found execution is emitted as the `Reach` derivation itself, the shape `Refute.lean:30–35` documents: `Reach.step` per `CStep` constructor, `rfl` for every evaluation premise, `(v := …)` for `havoc` values, `CStep.atomic` with the body's `BigStep` derivation from the M1 mirror (or `LHL.Interp`'s `run_sound`, `Interp/Sound.lean:165`, when S3 shows reduction is cheaper), closed by `not_cholds_of_fault_mkCEntry` or `not_cholds_of_post_mkCEntry`.

- Rejected: a fuel interpreter for `CStep` in Lean with a soundness proof, closed by `decide` — new proved code that LHL lacks, and still one schedule to name. Rejected: `decide` on `Reach` — not decidable (havoc, unbounded).
- motivated_by [[constraints#LHL is the only trusted semantics]] (the kernel checks the derivation against `Semantics.lean`); supersedes nothing.

### D-M6-3 RG certificates as a λHoare Lean structure (new)

`LambdaHoare.Conc.RGCert` holds what `RG.ProgramProvable` existentially quantifies (`Gh`, `table : RGTable Gh`, `rely`, `guar : Act Gh`, `pre : State → GAssn Gh`) and per-node annotations in pre-order: thread specs for each `par` (`R₁ G₁ P₁ Q₁`, `R₂ G₂ P₂ Q₂` of `Triple.par`), loop invariants for `whileDo`, optional branch preconditions for `ite`, optional cuts for `seq`, and a list of hint lemmas (names of declarations in the certificate file) that residual tactics may use. It is written in Lean, elaborated by Lean, read by ELPI through reflection.

- Rejected: reuse `LHL.Vcgen.Annots` — it has no rely, guarantee, ghost or thread specs. Rejected: ELPI fact files — same reasons as for sequential certificates.
- motivated_by [[decisions#Certificates are LHL Annots in Lean files]] (same principle: certificates are data, in Lean); motivated_by [[glossary#Certificate]].

### D-M6-4 Atomic bodies proved by the WP proof layer (new)

`Triple.atomic`/`Triple.await` need `AtomicPost`; `lh_rg` obtains it with `AtomicPost.of_wp` from a `WpD` derivation that M3's `lh_wp` builds for the sequential body (e.g. GC's `reachCode` nests), invariants from the certificate's atomic entries.

- Rejected: unfolding `AtomicPost` to `LHL.Safe` and reasoning on `BigStep` — `LHL.Safe` and `LHL.BigStep` are forbidden in `arms/conc-rg.json`.
- motivated_by [[decisions#Two layers in ELPI over the LHL kernel]]; motivated_by [[constraints#Results stay comparable with Meta's]].

### Constraint amendment to record

[[constraints#LHL is the only trusted semantics]] names `Core.lean` only. For `LHL.Conc.*` statements the semantics of record is `Core.lean` plus `concurrency/LHLConc/Syntax.lean` and `Semantics.lean` at the same pin (marked TRUSTED in their headers). Source: LHL `concurrency/README.md`. It constrains D-M6-2 and every M6 theorem.

## Components

```mermaid
flowchart LR
  subgraph untrusted [λHoare, untrusted]
    R[reflect CProgram / CSpec] --> S[lh.conc.search<br/>preemption bound, M2 domain]
    S --> St[lh.cstep: 44 clauses]
    St --> Ev[lh.eval M1 mirror]
    S -->|witness schedule| W[Reach term builder]
    C[RGCert in certs/conc/*.lean] --> RG[lh.rg: Triple.* rules]
    RG --> WP[lh_wp for atomic bodies]
    RG --> Res[residual goals: Stable, Guar, step obligations]
  end
  W -->|not_cholds_of_*_mkCEntry| K1[¬ LHL.Conc.CHolds spec prog]
  RG -->|⟨Gh, Γ, Rl, Gu, Pm, …⟩| K2[LHL.Conc.RG.ProgramProvable spec prog]
  Res -->|omega / simp / hint lemmas| K2
  K2 --> EX[lh_export → conc-rg template → lhl-check]
  subgraph trusted [trusted: kernel + Core.lean + LHLConc Syntax/Semantics]
    K1
    K2
  end
```

## ELPI side and Lean side

ELPI: reflect the `CProgram` to a first-order AST; step runtime terms on finite states `st Globals Arrays Locals`; schedule; record the step derivation; apply RG rule theorems backwards with assertions as λ-terms. Lean: elaborate the emitted term (`exact`), run residual tactics, kernel-check. The kernel sees only `LHL.Conc.*`, `LHL.*` and core constants.

**Interleaving step** — `CStep.parLeft` (`Semantics.lean:281`): `CStep F r₁ {glob := σ.glob, loc := ℓ₁} res → CStep F (.par ℓ₁ r₁ ℓ₂ r₂) σ (res.inPar σ (fun r ℓ => .par ℓ r ℓ₂ r₂))`:

```elpi
% CStep.parLeft — Semantics.lean:L281
lh.cstep F (par L1 R1 L2 R2) (st G A L) Res {{ LHL.Conc.CStep.parLeft lp:D }} :-
  lh.cstep F R1 (st G A L1) Res1 D,
  lh.inpar (st G A L) (r\ l\ par l r L2 R2) Res1 Res.
```

For `main := CMD (G "c" ::= 1) ∥ CMD (G "c" ::= 2)` and post `c = 2`, the search finds right-then-left and emits exactly the term `Refute.lean:30–35` documents:

```lean
LHL.Conc.not_cholds_of_post_mkCEntry (gv := fun _ => 0) (contents := fun _ => [])
  rfl trivial
  (.step .par (.step (.parRight (.gassign_ok (v := 2) rfl))
    (.step (.parLeft (.gassign_ok (v := 1) rfl)) (.step (.parDone rfl rfl) (.done rfl)))))
  (by unfold spec; decide)
```

**RG sequence** — `Triple.seq` (`RG/Rules.lean:118`), `M` a unification variable fixed by the second premise's precondition or, when that is not stable, by a certificate cut:

```elpi
% Triple.seq — RG/Rules.lean:L118
lh.rg Cx P (cseq C1 C2) Q R {{ LHL.Conc.RG.Triple.seq (M := lp:M) lp:D1 lp:D2 }} :-
  lh.rg Cx M C2 Q R D2,     % second premise first: its precondition fixes M (as D-M3-2)
  lh.rg Cx P C1 M R D1.
```

`lh_rg` never unfolds `Triple`, `SafeN` or `StepSafe` (forbidden in `arms/conc-rg.json`): stability (`Stable Rl P`, `RG/Assn.lean:187`) and guarantee (`Guar`, `RG/Triple.lean:86`) goals are closed with `Stable.*` and `Guar.*` lemmas from `LHLConc.RG` and the certificate's hint lemmas.

## Agent-facing design

- **Human or LLM writes:** the `RGCert` (rely, guarantee, ghost, thread specs, loop invariants, cuts, hint lemmas) and, for refutation, nothing — search is mechanical. Certificates for the targets start from Meta's proofs: `Programs/ParallelQuickSortRG.lean` (`Γ`, `lPre`, `lPost`, `rPre`, `rPost`, `rRely`, `mPre`, `mPart`, `mFork`) and `Programs/OnTheFlyGC/CoarseRG*.lean`.
- **Mechanical:** stepping, scheduling, `Reach` terms, rule application, intermediate assertions, atomic-body WP derivations, export.
- **Structured errors** (both tactics): `{rule: "Triple.par", goal: "⊢ Stable R₁ Q₁", cert_entry: "threads[0].post", doc: "docs/lh/conc-rg.md#par"}`; for search failures `{result: "not refuted", domain: {...}, fuel: 2000, preemptions: 3, schedules: 18234}`, never "correct".
- Files stay small: one certificate file per program, RG lemmas per thread in separate files, each checked with `lake env lean` in seconds (GC certificate split by thread, as Meta splits `CoarseRGMut`, `CoarseRGMark`, `CoarseRGApp`).

## Risks / Trade-offs

| Risk | Mitigation |
|---|---|
| GC state space too large (marking loops, `havoc` choices) | Atomic `reachCode` is one step; local steps are not scheduling points; `M ≤ 4`; preemption bound ≤ 3; visited set threaded as an ELPI map keyed on a canonical (`Rt`, state) encoding; report the bound reached |
| Long `Reach` chains slow in the kernel | Measure in S3 style; `Reach.of_steps` (`Lemmas.lean:87`) to fold thread-local runs; `let`-shared sub-derivations; shortest witness first by iterative deepening |
| GC precondition `∀ j, 0 ≤ j → j < M → …` not `Decidable` as stated | ELPI evaluates the bounded quantifier; Lean side proves `hpre` by `omega` case split on `j` then `decide`; otherwise refuse clearly |
| `Triple.seq`'s `M` not stable when inferred | Certificate cuts per `seq` node; error names the node |
| GC RG obligations need graph lemmas (`GraphLemmas.lean`) | Hint lemmas live in the certificate file and are inlined on export, as Meta's reference does (`refs/blogpost/conc-rg/gcCoarse.lean`) |
| Quicksort mutant not actually buggy | The mutant `pqsOverlap` is confirmed by a first run before its scenario is fixed; if not refuted within bound 3, replace it with another test-only mutant and update the scenario |
| `LHLConc` build not reachable from our Lake setup | S1 adds `LHLConc` as an extra target of the LHL dependency; fallback: build it in the grader container (M5) |

## Measurements (bench/results/M6.json)

- Refutation, per program: result, preemption bound and fuel reached, schedules explored, witness length (steps), ELPI wall time, elaboration and kernel time, heartbeats.
- RG, per target: rule nodes by kind, `seq` assertions unified versus cut, residual goals by closing tactic, certificate size (characters, lines) versus Meta's reference region (`refs/blogpost/conc-rg/*.lean`), heartbeats, `lhl-check` verdict in the `conc-rg` arm.
