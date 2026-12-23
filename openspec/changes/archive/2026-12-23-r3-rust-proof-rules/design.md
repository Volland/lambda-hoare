## Context

R1 exports `LambdaHoare.Rust.Llbc.Exec` and defines `Safe`, `Contract` and `FnHolds` in `Statement.lean`. R2 produces `<f>.image` and `<f>.spec`. M3 builds the Track A proof layer: one ELPI clause per `WpD`/`HoareP` rule, intermediate assertions as logic variables, and certificates as LHL `Annots` ([[decisions#Two layers in ELPI over the LHL kernel]], [[decisions#Certificates are LHL Annots in Lean files]]). R3 reuses that machinery over a Rust WP judgment.

The LHL shapes R3 copies, read from the pinned clone:

- `WpD.seq {Q σ c₁ c₂} (M : Assn) : WpD F Γ c₁ (onOk M Q) σ → (∀ τ, M τ → WpD F Γ c₂ Q τ) → WpD F Γ (.seq c₁ c₂) Q σ` (`LHL/WP/WP.lean:127`), with `onOk` at `:77`.
- `WpD.whileDo … (I : Assn)` with its four premises (`:142`).
- `WpD.call` by contract, with `(Γ p).pre (σ.glob, vs)` and a `∀ e, (Γ p).post …` premise (`:151`).
- `Valid F Γ` (`:172`) and `ProgramWp` (`:179`), with soundness in `programProvable_iff_holds` (`LHL/WP/WPSoundAndComplete.lean:410`).
- `ProcAnn { spec, invs, cuts, arity }` and `Annots := List (PName × ProcAnn)` (`LHL/Vcgen/Vcgen.lean:224`, `:232`).
- `Inv := State → State → Prop` (`:72`).

Aeneas's symbolic semantics (Ho, Fromherz and Protzenko, ICFP 2024) runs LLBC on symbolic values and proves this sound for borrow checking. R3 borrows the idea, symbolic values in a state whose loan structure is concrete, and needs no region abstractions because calls go by contract.

## Goals / Non-Goals

**Goals:**

- A WP judgment with one rule per LLBC statement form, proved sound against `Exec`.
- ELPI building its proof terms, with the certificate reduced to loop invariants and contracts.
- `FnHolds` theorems for six example functions, axiom-clean.
- Errors that tell an agent which certificate entry to change.

**Non-Goals:**

- Completeness of `Wp` (LHL proves it for `WpD`; R3 does not need it to verify functions).
- Termination.
- Region abstractions, or joining borrow graphs at loop heads.
- A Rust VCGen.

## Decisions

### D-R3.1 The Rust WP is a Lean inductive proved sound, not part of the export (new)

**Choice:** `Wp` and `WpBlock` are hand-written Lean inductives in `Proof/Wp.lean`, with `Wp.sound : Valid F Γ → (∀ fr n tr, st = .st_mk fr n tr → TraceOk ext tr) → Wp F Γ ext s Q st → Safe F s st Q` proved by induction on `Exec`. The `TraceOk` hypothesis is what makes the `opaque` case sound; it holds of every suffix of a `TraceOk` trace, so it survives the events a run consumes.

**Rejected:**

- Writing the WP as LF rules and exporting it. That would put the proof rules in the trusted base, and LF cannot state their `∀ τ, M τ → …` premises over Lean propositions.
- Proving directly against `Exec` with no rules. That gives no clause-per-rule proof search.

**Reasons:** proof rules are untrusted ([[constraints#Rust semantics is the exported signature]]), and soundness carries them, as `programProvable_iff_holds` does for LHL. Edges: `motivated_by:: [[constraints#Rust semantics is the exported signature]]` and `motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]`.

### D-R3.2 Wp premises are the exported relations, inverted symbolically (amended 2026-12-21)

**Choice:** `Wp`'s leaf rules state their premises over the export's own relations (`Eval_rv`, `Write`, `Callk`, …), each the inversion of its `exec` clause. `rs_inv` (`Proof/Inv.lean`, over R1b's `inv_tac`) inverts them on states whose payloads are free variables. The bit-arithmetic judgments (`Iadd`, `Cmpu`, `Udiv`, …) are never inverted, since that unfolds bit by bit; their facts come from forward lemmas (`Proof/Arith.lean`, `Div.lean`) closed by `rs_arith`.

**Amended** by the owner's decision of 2026-12-21, adopting the first R3 run's route. The original choice was functional evaluators (`Proof/Eval.lean`) with iff lemmas, premises closed by `rfl`. The first run found that R1b's uniqueness lemmas and `inv_tac` already invert every judgment reachable from `exec`, so evaluators would duplicate the signature, while `rfl` does not apply to symbolic payloads anyway.

**Rejected:**

- Functional evaluators proved equal to the relations (the original choice): a second copy of the semantics, about 200 constructors, for facts `inv_tac` already gives.
- Well-founded definitions: they do not reduce in the kernel (`tg.md/lean-practices.md` item 7).

**Reasons:** one definition of each judgment, the exported one. Edge: `motivated_by:: [[decisions#Uniqueness by recursors and a mode analysis]]`.

### D-R3.3 Rust certificates have the shape of LHL `Annots` (new; realizes the Track B analogue)

**Choice:** in `Proof/Cert.lean`:

```lean
abbrev RsInv := List Arg → Llbc.St → Llbc.St → Prop   -- arguments, entry state, head state
structure FnAnn where
  invs : List RsInv := []
  contract : Option CallSpec := none   -- how callers may call it; the spec is the generated one
abbrev RsAnnots := List (Nat × FnAnn)
```

Loops and switches are numbered in pre-order per function, as in LHL's VCGen. `RsCandidates := List (Nat × List FnAnn)` is tried in order. Invariants are written with untrusted view helpers (`LocalIs st 2 (.v_int .u32 s)`, `Val.sumTo es n`) defined in `Proof/Cert.lean`, and see the arguments as specifications do (`match args with | [.shr (.v_array es)] => …`), so a slice's elements are named without reading the caller's frame. The tactic frames an invariant: at the loop's head the state is the entry state with the slots the body writes, and the borrow counter, replaced by fresh variables (amended 2026-12-21: the arguments and the framing).

**Rejected:**

- Invariants as `#[lh::invariant]` attributes in Rust, which would mix certificates into the crate.
- An ELPI fact-file format, rejected for Track A as `lhc-elpi`.

**Reasons:** the `lh` agent writes the same kind of object on both tracks. Edge: `motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]`.

### D-R3.4 Symbolic values are free variables in states of concrete shape (amended 2026-12-21)

**Choice:** the planner (`rust/elpi/lh_rs_proof.elpi`) walks the image and answers a plan: the `Wp` rule for each statement and the loops' pre-order numbers. Lean runs it on the goal `FnProvable`. Argument payloads are Lean free variables, split by their types (`ArgsTy`) into states of concrete shape: frames, loan ids and value constructors concrete, integer bits and slice contents symbolic. Each `Wp.seq` assertion `M` is found by higher-order pattern unification when `Wp.seq` is applied.

**Amended** by the owner's decision of 2026-12-21: ELPI plans and Lean builds the term, instead of ELPI emitting `{{ }}` terms with `pi` eigenvariables. Lean's own unifier already solves `M` as ELPI would, and the residual goals need Lean's context anyway.

**Rejected:**

- Aeneas region abstractions and borrow-graph joins. They are needed only for loops that carry reborrows, which are out of scope.
- Fully symbolic states (an unknown frame shape): every evaluation fact would then need case splits.
- ELPI building the whole term (the original choice): two unifiers for one job.

**Reasons:** safe Rust's loan structure at each program point is known statically. It is what the borrow checker accepted. Edge: `motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]`.

### Proof flow

```mermaid
flowchart TB
  IMG["<f>.image, <f>.spec (R2)"] --> TAC["lh_rs_wp cert := f.cert"]
  CERT["rust/certs/f.lean : RsAnnots<br/>(LLM or human)"] --> TAC
  TAC --> ELPI["lh_rs_proof.elpi<br/>one clause per Wp rule<br/>M by HO pattern unification<br/>symbolic values = pi"]
  ELPI -->|"{{ Wp.cons … }} terms"| LEAN["Lean: lean.infer each term"]
  LEAN -->|residual goals| TACS["omega · simp_all · decide"]
  LEAN --> THM["theorem f_holds : FnHolds ext prog f.id f.spec"]
  THM --> SOUND["Wp.sound / fnProvable_holds (proved once)"]
  SOUND --> K["kernel + Llbc.lean + Statement.lean"]
```

### Representative clause and the Lean term it emits

The rule for a block `s ; rest` mirrors `WpD.seq` (`LHL/WP/WP.lean:127`):

```lean
-- Proof/Wp.lean
| cons {Q st s rest} (M : Llbc.St → Prop) :
    Wp F Γ ext s (onOk M Q) st → (∀ τ, M τ → WpBlock F Γ ext rest Q τ) →
    WpBlock F Γ ext (.b_cons s rest) Q st
```

```
% WpBlock.cons — rust/LambdaHoareRust/Proof/Wp.lean; mirrors WpD.seq (LHL/WP/WP.lean:127)
% G carries both Γ and ext.
% rest first, at an eigenstate t: the side conditions it cannot close are collected into M t
% (pattern unification, M applied to the eigenvariable t); then s is proved against onOk M Q.
pred lh.rs.wp.block i:term, i:term, i:term, i:term, i:term, o:term.
lh.rs.wp.block F G {{ Llbc.Block.b_cons lp:S lp:Rest }} Q St
    {{ LambdaHoare.Rust.Proof.WpBlock.cons lp:M lp:D1 lp:D2 }} :-
  D2 = {{ fun τ hτ => lp:(D2B τ hτ) }},
  (pi t h\ lh.rs.assume (M t) h => lh.rs.wp.block F G Rest Q t (D2B t h)),
  lh.rs.close-open M,                        % M t = C₁ ∧ … ∧ True
  lh.rs.wp.stmt F G S {{ LambdaHoare.Rust.Proof.onOk lp:M lp:Q }} St D1,
  lean.infer {{ LambdaHoare.Rust.Proof.WpBlock.cons lp:M lp:D1 lp:D2 }} _.
```

For `incr` (`*x += 1`; Charon emits `Assert { check_kind: Overflow(Add …) }` and then the `Add(OverflowMode::Panic)` assignment), ELPI infers:

```lean
LambdaHoare.Rust.Proof.WpBlock.cons
  (M := fun τ => ∃ a, LambdaHoare.Rust.Cert.DerefIs τ 1 (.v_int .u32 a) ∧ a + 1 < 2 ^ 32)
  (Wp.assert_ok (by rfl) …) (fun τ hτ => WpBlock.cons … (Wp.assign (by simp only [evalRvalue?, …]) …))
```

The only certificate is `incr.spec` (from R2). The bound `a + 1 < 2^32` comes from `*x < 100` through `omega`.

### Sides

- **ELPI:** rule choice, intermediate assertions, eigenvariables, and backtracking over candidates.
- **Lean:** elaborates every emitted term with `lean.infer`, and runs the residual tactics.
- **The kernel:** checks the theorem `FnHolds …`, whose proof goes through `fnProvable_holds`, which is proved once.

### Agent-facing design

- **An LLM writes:** `rust/certs/<f>.lean`, which holds loop invariants (`RsInv`) and contracts of callees without specs. It never writes proof terms.
- **Mechanical:** everything else.
- **Errors:** `lh_rs_wp` failures are structured, for example: `lh_rs_wp: rule Wp.loop (loop #0 of sum_slice) — invariant does not imply the guard evaluates: goal ⊢ ∃ b, evalOperand? τ (op_copy (p_local 5)) = some (.ok (.v_bool b)); certificate entry: sum_slice.cert.invs[0]; see rust/docs/proof.md#loop-guard`.
- **File size:** one certificate and one proof file per function, each checking alone in seconds. `Wp.lean` holds the rules only; soundness is in `WpSound.lean`.

## Risks / Trade-offs

- **Proof terms too large for real functions.** Mitigation: share subterms with `let`, measure (as Track A's S3/M3), and fall back to emitting a tactic script for long blocks.
- **Evaluation facts on symbolic states do not reduce by `rfl`.** Mitigation: `simp only` with the evaluator equations, and keep payloads, not shapes, symbolic (D-R3.4).
- **Invariants over raw states are hard to write.** Mitigation: view helpers (`LocalIs`, `DerefIs`, `ArrayAt`), worked examples in `rust/docs/proof.md`, and the structured errors above.
- **Soundness proof effort over a generated encoding** (risk named in [[decisions#Rust semantics as an LF signature on LLBC]]). Mitigation: prove one rule per file, start from `assign`/`cons`/`loop`, and keep `Exec` inversion lemmas generated alongside the export where possible.
- **Unsigned and signed spec mismatch** (bit patterns vs `Int.bmod`). Mitigation: simp lemmas `bmod_of_lt` and similar, proved once.

**Measurements** go to `bench/results/R3.json`, per example function:

- proof-term size;
- elaboration and kernel time;
- heartbeats (not pinned in tests);
- certificate size against body size;
- how many intermediate assertions were inferred and how many residual goals went to each tactic;
- candidates tried.
