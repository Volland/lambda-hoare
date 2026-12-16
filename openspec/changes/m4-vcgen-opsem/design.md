## Context

LHL's VCGen method (`LHL/Vcgen/Vcgen.lean`) is "annotate, generate, discharge": `annot c invs cuts` (`:169`) overlays invariants and cuts in pre-order, `vcj F Γ U V σ₀ R k c K σ` (`:516`) is the generator in continuation style with markers (`At`, `Lbl`, `Hyp`, `Join`, `Rest`, `InProc`, `:306–311`) that name goals, and `ProgramProvable` (`:610`) is `intro A invs cuts (procs : ProcsVC P A) (main : MainVC P A S invs cuts)`. Its arm forbids `LHL.BigStep*`, `LHL.Safe*` and `LHL.ExactContracts*` (`arms/vcgen.json`).

LHL's opsem method proves `Holds` (`LHL/Core.lean:609`) from the definitions. Its arm (`arms/opsem.json`) forbids no constant, but its scope is the import closure of `LHL.Opsem.Scope`: `Core`, `Notation`, `Interp.Sound`, `Lib.Data`; no evaluation lemmas, no `run_complete` (`docs/arms/opsem.md`). In `Holds`, `BigStep` occurs only as a hypothesis (`Safe F c σ Q := ∀ o, BigStep F c σ o → …`, `:587`), so a proof inverts derivations; it never builds one. Meta's reference proofs do this by hand (`LHL/Opsem/Worked.lean:49`, `ExamplesLoop.lean`, `ExamplesRec.lean`).

M3 delivered the proof-layer driver, the certificate reader, invariant framing, `#lh_arm_check` and the error format ([[decisions#Two layers in ELPI over the LHL kernel]], [[decisions#Certificates are LHL Annots in Lean files]]).

## Goals / Non-Goals

**Goals:** `lh_vcgen` and `lh_opsem` prove the M3 programs (`arrayMax`, `factProg`, `clampProg`, `searchProg`) from the M3 certificates; each theorem axiom-clean and inside its arm; ELPI's VCs checked against `vcj`; numbers for P1 in `bench/results/M4.json`.

**Non-Goals:** export into task templates (M5); a faster VC generator than LHL's; total correctness; using `LHL.Interp.Complete` or `bigStep_iff_run` (out of the opsem scope).

## Decisions

### D-M4-1 VCs computed in ELPI, checked by definitional equality against vcj

ELPI mirrors `annotAux`, `vcj` and `rel` clause by clause, keeping LHL's markers, and computes each procedure's conditions with `σ₀` and the initial state under `pi`. `lean.defeq` compares them with the unfolded `ProcVC`/`MainVC` body before any proof is built; ELPI then splits the conditions into a proof skeleton (`And.intro`, `fun h => …`) with the leaves as tagged residual goals. The kernel sees `ProgramProvable.intro A invs cuts procs main` where `procs` and `main` are typed by LHL's own definitions.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {weight: primary}
- motivated_by:: [[constraints#Results stay comparable with Meta's]]

Rejected: calling LHL's `vc_split` in Lean (no ELPI work, so nothing to measure for P1); rejected: trusting ELPI's VC without the defeq check (an ELPI bug would only surface as a kernel type error far from its cause, and the reference-wins rule needs a named mismatch).

### D-M4-2 Opsem through a Safe rule library proved by BigStep inversion

`LambdaHoare.Opsem.Rules` states WP-shaped rules over `LHL.Safe` (`safe_lassign`, `safe_seq (M)`, `safe_ite_cases`, `safe_while (I)`, `safe_call`, …) proved by `cases` on `BigStep` and, for loops, induction on the derivation; recursion goes through `procHolds_of_bodies`, proved by induction on call depth. The ELPI clauses are M3's WP clauses with `WpD.<ctor>` replaced by `safe_<ctor>`, so `M` is inferred the same way.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary, note: "opsem scope excludes WpD and Lib.Eval"}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Rejected: going through `WpD` and `LHL.WP.programProvable_iff_holds` (outside the opsem scope, and it would be the WP method in disguise); rejected: `bigStep_iff_run` + `simp [run]` (`LHL.Interp.Complete`, out of scope); rejected: ELPI emitting raw `BigStep.casesOn` terms per program (huge terms, and nothing an agent or a reader can follow).

### D-M4-3 Certificate split for VCGen

`A` is the certificate without `main`'s entry; `invs` are `main`'s and the cuts are `[]` (λHoare certificates hold no cut, [[decisions#Certificates hold no cuts]]); `main`'s `spec` is not used, as in `ProgramProvable.of_main` (`LHL/Vcgen/VcgenHelpers.lean:723`). Invariants stay unframed in the certificate because `vcj` frames them; M3 frames them itself (M3's D-M3-3), so one certificate serves all four methods.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {weight: primary}

```mermaid
flowchart LR
    C[certs/x.lean: Annots] --> R[lh_cert.elpi: read, pre-order]
    R --> V[lh_vcgen.elpi: annotAux, vcj, rel clauses]
    V -->|ELPI VC with markers| D{lean.defeq vs ProcVC / MainVC}
    D -->|mismatch| X[error: vc mismatch at marker path; LHL wins]
    D -->|equal| S[splitter: proof skeleton + tagged leaves]
    S --> L[vc_arith / omega / simp_all]
    R --> O[lh_opsem.elpi: M3 WP clauses over safe_* rules]
    O --> L2[residuals: omega / simp_all, opsem scope only]
    L --> K[kernel: LHL.Vcgen.ProgramProvable S P]
    L2 --> K2[kernel: LHL.Holds S P]
```

### Representative clauses and emitted terms

```elpi
% vcj.lassign — Vcgen/Vcgen.lean:L519
lh.vcj Env K (app {{LHL.Vcgen.ACmd.lassign}} [X, E]) Kont S VC :-
  lh.ix.next asgn K N,                                    % N = k.asgn + 1
  VC = {{ LHL.Vcgen.At "assign" lp:{{N}}
            (LHL.Vcgen.OkThen (LHL.evalExpr lp:{{E}} lp:{{S}})
              fun v => LHL.Vcgen.Rest (lp:{{Kont}} (LHL.State.updLocal lp:{{S}} lp:{{X}} v))) }}.

% safe_lassign — inverts BigStep.lassign_ok (Core.lean:L433), BigStep.lassign_err (Core.lean:L436)
lh.opsem (app {{LHL.Cmd.lassign}} [X, E]) Q S Pf :-
  lh.eval-fact E S V HEv,                                 % HEv : evalExpr E S = .ok V, by rfl
  lh.post Q {{ .ok (LHL.State.updLocal lp:{{S}} lp:{{X}} lp:{{V}}) }} HQ,
  Pf = {{ LambdaHoare.Opsem.safe_lassign lp:{{HEv}} lp:{{HQ}} }}.
```

For `"i" ::= 1` in `arrayMax`'s `main`, the VCGen side yields `At "assign" 2 (OkThen (evalExpr (.lit 1) σ) fun v => Rest (K (σ.updLocal "i" v)))`, which `lean.defeq` matches against `vcj`'s equation at `:519`, and whose proof is the proof of `K (σ.updLocal "i" 1)` (the `OkThen` reduces). The opsem side emits:

```lean
theorem safe_lassign {F : ProcTable} {x : Var} {e : Expr} {σ : State} {v : Int}
    {Q : Exit → Prop} (hv : evalExpr e σ = .ok v) (hq : Q (.ok (σ.updLocal x v))) :
    Safe F (.lassign x e) σ Q := by
  intro o h
  cases h with
  | lassign_ok hv' => rw [hv] at hv'; cases hv'; exact ⟨_, rfl, hq⟩
  | lassign_err hv' => rw [hv] at hv'; cases hv'

-- emitted: LambdaHoare.Opsem.safe_lassign (rfl : evalExpr (.lit 1) σ = .ok 1) hQ
```

## Risks / Trade-offs

- **No cuts in `vcj`.** λHoare certificates hold no cut (`lh-certificates#Certificates hold no cuts`), so `vcj` carries the continuation into both branches of every conditional, and VCs can grow with the number of paths. Mitigation: measure VC size per program in `bench/results/M4.json`; a growth problem is reported to the human, not solved by re-admitting cuts.

- **Defeq check of `vcj` too slow in `lean.defeq` or the kernel** → check per procedure, not per program; keep markers (they are `def`s that unfold in one step); S3's numbers and `bench/results/M4.json` decide; fallback: check per `At` region.
- **Recursion rule over `BigStep` is hard to prove** → follow LHL's own soundness proofs (`LHL/WP/WPSoundAndComplete.lean`) for the induction shape; it is proved once, in `Rules.lean`, for all programs.
- **Opsem rule library outgrows inlining** → the 600-line budget is a requirement; rules are general, not per program.
- **Evaluation facts in opsem lack `Lib.Eval`** → facts on symbolic states close by `rfl` when `evalExpr` reduces; otherwise local helper lemmas in `Rules.lean` proved from `Core` definitions only.
- **Shared ELPI clauses for WP and opsem drift** → one clause table parameterized by rule names; `check-mirror.py --opsem` checks the table's opsem column.

**Measurements** (`bench/results/M4.json`, per program × method): ELPI VC computation time, `lean.defeq` time, VC size (`Expr.size`), residual goals by tag and closing tactic, kernel time, heartbeats, proof-term size; for opsem, rules used and `opsem_rules_lines`; comparison with the sizes of LHL's reference proofs in `LHL/Examples/Vcgen.lean` and `LHL/Opsem/Examples*.lean`.

## Agent-facing design

The agent writes only the certificate, the same file as for WP and Hoare. Errors use M3's block format, with the `vcj` case or `safe_*` rule as the rule, LHL's marker path as the position (`main.while1.inductive`), and doc pointers `docs/vcgen.md`, `docs/opsem.md`. `tests/Vcgen.lean` and `tests/Opsem.lean` hold one program per section; `Rules.lean` checks alone with `lake env lean` in seconds.
