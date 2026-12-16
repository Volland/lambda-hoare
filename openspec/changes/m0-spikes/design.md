## Context

λHoare restates LHL's semantics and proof methods as λProlog clauses in lean-elpi, and proves safe Rust through an LLBC semantics written as an LF signature (HANDOVER §1–§2). Both tracks rest on facts nobody has checked yet. M0 checks them with six spikes, small enough to finish in a few days, each with a fixed "done when" condition (HANDOVER §8). This change creates the workspace the spikes run in. It also fixes how a spike's answer becomes part of the plan: as a decision in `tg.md/decisions.md`, with its numbers in `bench/results/`.

Facts already checked by reading the sources, which the spikes do not need to repeat:

- `BigStep` has 39 constructors (`LHL/Core.lean:430–572`), `Fault` has 7 (`Core.lean:68`), `Expr` has 11 and `BExpr` 7 (`Core.lean:189`, `:208`).
- The refutation lemma is `LHL.Interp.not_holds_of_runRefutes` (`LHL/Interp/Sound.lean:345`), not `LHL.not_holds_of_runRefutes` as HANDOVER §8 M2 writes it. It takes `hmain`, `hentry : IsEntryState prog σ₀`, `hpre`, `hbad` and `h : runRefutes (run n prog.table proc.body σ₀ hs) bad = true`. Meta's own refutations close `h` by `decide` (`LHL/Examples/WP.lean:365–398`).
- Every benchmark arm's scope imports `LHL.Interp.Sound` but not `LHL.Interp.Entry` (`LHL/WP/WPHelpers.lean:92`, `docs/arms/wp.md`). So `mkEntry` and `not_holds_of_runMain` are not available inside benchmark task files.
- lean-elpi's integer `div` and `mod` truncate (`Int.tdiv`, `Int.tmod`, `Elpi/Core/Builtins.lean:286–289`), while LHL's `IntBinOp.div`/`mod` are Euclidean (`Core.lean:85–88`). lean-elpi has no bitwise builtins. Both facts matter to M1, not to M0.

## Goals / Non-Goals

**Goals:** a pinned build of both tracks; one decision per spike, made from evidence; timings that M2, M3 and R1 can plan against; a Charon and an LF answer before Track B's design is fixed.

**Non-Goals:** building any layer beyond what a spike needs; performance work; CI beyond one build job; choosing between proof-term sharing and tactic fallbacks (S3 only measures).

## Decisions

### Spikes as standalone files, answers as decisions

Each spike is one directory, `spikes/S<n>/`, holding Lean files that `lake env lean` checks alone in seconds (S5 holds a Rust crate instead). The outcome is a `Decision` section in `tg.md/decisions.md` with `<option>` elements for the route taken and the fallback, `motivated_by::` edges to the decision the spike tests, and `supersedes::` when it switches one. Rejected alternatives: outcomes kept only in the spike's README (invisible to `tg cypher` and to later agents); one combined M0 report (a failed spike would hide behind passed ones).

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

### S1: pin by commit and tag, no Mathlib

`lakefile.lean` requires LHL by `git … @ "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"` and lean-elpi `@ "v0.4.6"`. Both are on `leanprover/lean4:v4.35.0`, and LHL has no dependencies (`lakefile.toml`). Rejected: vendoring LHL (would copy `Core.lean`, against [[constraints#LHL is the only trusted semantics]]); following `main` (LHL's helper names may change).

### S2: try derivation first, record a clash as a reason to hand-write

`deriving instance Elpi for LHL.Cmd` must work on types declared in another package, and the derived ELPI constants must not collide. LHL reuses short constructor names across types (`IntBinOp.add`/`BvBinOp.add`, `BExpr.not`/`BvUnOp.not`, `Cmd.ret`/`Exit.ret`). If derivation fails or collides, the fallback is `elpi/lh_reflect.elpi`, written by hand with one clause per constructor and headed like the mirror clauses. Rejected: reflection through `Repr` strings, which are not stable across Lean versions and lose the structure.

### S3: measure before choosing the refutation route

D5 says refutations go through `LHL.Interp.run` and the kernel's `decide`. S3 measures that route on `arrayMaxBuggy` (Meta's own counterexample `n = 1, a = [-1]`, `LHL/Examples/WP.lean:371`) at growing fuel and array sizes. It also measures `rfl` on `evalExpr` premises inside `WpD` terms, which M3 relies on. The fallback, explicit `BigStep` derivations, is usable only outside the WP, Hoare and VCGen arms, because those arms forbid every `LHL.BigStep.*` constant (`arms/wp.json`). So a switch can only change how λHoare's own theorems and the opsem arm refute. The other fallback, raised `maxHeartbeats` with a justifying comment, stays local to each refutation.

- motivated_by:: [[constraints#Results stay comparable with Meta's]]

### S4: unfold with `lean.whnf`, normalise literals in ELPI

The S4 query quotes the program constant, calls `lean.whnf` until the head is a constructor of `LHL.Program`, `LHL.Proc` or `LHL.Cmd`, and recurses. `LHL.Notation` builds names by string coercion and numbers by `OfNat`, so whnf exposes `LHL.Var.mk "m"` and integer literals in several forms (`OfNat.ofNat`, `Int.ofNat`, `Int.negSucc`, `Neg.neg`). One clause per form normalises them to an ELPI `int`. Rejected: `#eval`-printing the program to text and parsing it, which leaves the kernel's view of the term and needs a parser.

### S5: three attribute routes, and the syn fallback decided up front

Rust rejects unknown tool attributes unless they are registered. A proc-macro that expands to nothing (the `lh-spec` design) removes the attribute before Charon reads the crate. S5 therefore tries three routes: `#![register_tool(lh)]` enabled only when Charon builds (`cfg_attr`), the `lh-spec` macro, and doc-comment text. It records which of them reach LLBC item metadata. If none does, the `syn` fallback of [[decisions#Prusti-style contracts with a Lean escape hatch]] becomes the decision.

### S6: a fragment small enough to fail fast

The fragment has one value type, `i32`, one enum, `Box` and `&mut`. Its evaluation judgment is big-step over a heap of owned values, and its outcome is a value or a panic. `let` is the only binder (HOAS, `exp -> (val -> exp) -> exp`). The safety claim is checked twice: `lf_certify` produces an existential derivation, and a Lean theorem proved by `cases` on the exported family covers all outcomes. The second shows whether R3 can do inversion over the export. Rejected: starting from Aeneas's full LLBC rules (a failure would not say which feature broke).

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]

```mermaid
flowchart LR
  S1[S1 build LHL + lean-elpi] --> S2[S2 deriving Elpi]
  S1 --> S3[S3 kernel reduction]
  S1 --> S4[S4 whnf unfolding]
  S2 --> D4{reflect: derive or by hand}
  S4 --> D4
  S3 --> D5{D5 confirmed or switched}
  S1 --> S6[S6 LLBC fragment as #lf]
  S5[S5 Charon on 3 functions] --> D10{attributes: Charon or syn}
  S6 --> D12{Track B: LF export or Lean deep embedding}
  D4 --> M1[m1-execution-layer adjusted]
  D5 --> M2[m2-refutations adjusted]
  D10 --> R2[r2-rust-translator adjusted]
  D12 --> R1[r1-llbc-semantics adjusted]
```

## Representative clause (S2/S4 reflection)

The by-hand fallback of S2 has one clause per constructor in each direction. For `Cmd.seq` (`LHL/Core.lean:240`), reflection reads the whnf'd Lean term, and reification emits the Lean term:

```elpi
% Cmd.seq — Core.lean:L240
lh.reflect.cmd (app {{LHL.Cmd.seq}} [C1, C2]) (seq A1 A2) :-
  lh.reflect.whnf C1 C1', lh.reflect.cmd C1' A1,
  lh.reflect.whnf C2 C2', lh.reflect.cmd C2' A2.
lh.reify.cmd (seq A1 A2) {{LHL.Cmd.seq lp:{{T1}} lp:{{T2}}}} :-
  lh.reify.cmd A1 T1, lh.reify.cmd A2 T2.
```

On `arrayMaxBody` (`LHL/Examples/Programs.lean:48`), `lh.reify.cmd` emits `LHL.Cmd.seq (LHL.Cmd.lassign { name := "m" } (LHL.Expr.aread { name := "a" } (LHL.Expr.lit 0))) (LHL.Cmd.seq …)`. S2 accepts the route when `lean.defeq` holds between that term and `LHL.Examples.arrayMaxBody`, and `#guard` with `DecidableEq` agrees after elaboration.

## Agent-facing design

An agent runs the spikes. Only the S6 signature is creative work. Everything else is mechanical: pinning, quoting, timing, extracting. Each spike ends by printing one JSON line, `{"spike": "S3", "step": "decide@fuel100", "outcome": "ok|fail", "evidence": "<file:line or json path>", "decision": "<tg section or pending>"}`, so the agent's report is built from structured output rather than read from logs. CI, not the agent, decides "done": the build job and `tests/Axioms.lean`.

## Risks / Trade-offs

- **lean-elpi v0.4.6 is not on 4.35.0** → S1 records it; the remedy is a lean-elpi patch release, never edits to LHL.
- **Derived reflection silently encodes a type wrongly** → the round-trip `#guard` over all 12 programs of `LHL/Examples/Programs.lean` catches it, and the Lean value wins.
- **S3 numbers depend on the machine** → `bench/results/S3.json` records the machine and toolchain. Golden tests never pin heartbeats.
- **Charon nightly churn** → pin it in `rust/charon-version`. The LLBC JSON is committed, so a later diff shows what moved.
- **S6 passes on the fragment but R1's full semantics does not** → R1 grows the fragment one feature at a time, each exported and kernel-checked before the next is added.
- **Spike code drifts into production** → `spikes/` is outside the `LambdaHoare` library and is deleted at M1 archive, except the S2/S4 reflection code, which M1 moves.

**Measurements** written to `bench/results/`: `S1.json` (clean build wall time), `S2.json` (round-trip time per program), `S3.json` (wall ms and heartbeats per tactic, fuel and array length; `rfl` evaluation facts in `WpD` terms), `S4.json` (unfolding time per example program), `S5.json` (Charon run time, LLBC bytes per function), `S6.json` (exported lines and constructors, certify and check times).
