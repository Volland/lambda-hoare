## Context

M3 is where λProlog earns its place ([[glossary#Intermediate assertion]], [[decisions#Two layers in ELPI over the LHL kernel]]). LHL's WP judgment `WpD F Γ c Q σ` (`LHL/WP/WP.lean:83`, 17 constructors) is state-indexed: a derivation is a symbolic execution whose only abstraction points are `seq`'s `M` (`:127`), the loop invariant `I` (`:142`) and the contracts. LHL's Hoare judgment `HoareP F Γ P c Q` (`LHL/Hoare/Hoare.lean:79`, 15 constructors) is assertion-indexed: every leaf rule has a precondition `P` and `seq` (`:124`) has an implicit `R`. Meta's Hoare agent writes all of those by hand. Here they are logic variables.

The certificate is LHL's own `Annots` (`LHL/Vcgen/Vcgen.lean:232`; [[decisions#Certificates are LHL Annots in Lean files]]): per procedure a `ProcAnn` with `spec : Contract`, `invs : List Inv`, `cuts : List (Option Inv)`, `arity` (`:224`), and `Inv := State → State → Prop` (`:72`).

Inputs from earlier milestones: S2/S4 decide how a Lean `Cmd` and an `Annots` value reach ELPI (`deriving Elpi` or `lh_reflect.elpi`; `{{ }}` + `lean.whnf`); S3 measures the kernel cost of `rfl` evaluation facts inside a `WpD` term; M1 gives `lh.eval`/`lh.bigstep`; M2 gives the search domain of [[decisions#Refutation search with harvested constants]].

## Goals / Non-Goals

**Goals:** `lh_wp` and `lh_hoare` prove `arrayMax`, `factProg`, `clampProg` and `searchProg` (`LHL/Examples/Programs.lean:55, 111, 143, 230`) from certificates with invariants and contracts only; every theorem axiom-clean and inside its arm; a measured count of inferred assertions for P1.

**Non-Goals:** VCGen and opsem (M4); proof-text export (M5); total correctness; arithmetic in ELPI; improving LHL's helper tactics.

## Decisions

Each decision below is written to become a `Decision` section in `tg.md/decisions.md`; the edges use `tg ontology` names.

### D-M3-1 Assertions are ELPI functions over reflected states

An assertion is an ELPI term of type `term -> term` (lean-elpi's reflected `term`, `lib/elpi/lean.elpi:18`), applied to a `pi`-bound state; it becomes the Lean `fun σ => …` (`fun B T F`) only when a constructor term is built. Intermediate assertions are fresh variables solved by `pi s\ M s = t`, which is a higher-order pattern (Miller), so unification is decidable and gives the most general `M := s\ t`.

- motivated_by:: [[glossary#Intermediate assertion]] {weight: primary}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Rejected: Lean metavariables created with `lean.mk_mvar` and solved by Lean's unifier, because `M σ =?= t` arrives under a binder the elaborator has already instantiated, so Lean either fails or picks a constant approximation (the reason `apply` cannot do this, HANDOVER §2). Rejected: computing the precondition in Lean with `simp only [wp_calc, wp_simp_set]` (`LHL/WP/WP.lean:69`), which yields one big VC and no derivation, and exists only for WP.

### D-M3-2 Second premise first

`WpD.seq` and `HoareP.seq` build `c₂`'s derivation before `c₁`'s, so `M`/`R` is solved before it is needed. The trivial WP choice `M := fun τ => WpD F Γ c₂ Q τ` is rejected: it re-derives `c₂` once per exit of `c₁`, which is exponential on a chain of conditionals (`chain n`, `LHL/Examples/Vcgen.lean:262`); the unified `M` is the residue of `c₂`'s derivation, built once under `pi τ\`.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {note: "proof-term size risk"}

### D-M3-3 Loop invariants framed as in LHL's VCGen

The proof layer conjoins LHL's VCGen frame (`frameAfter`, `LHL/Vcgen/Vcgen.lean:412`) to each invariant, emitted inline as slot equalities. One certificate then works for WP, Hoare and VCGen, so the `lh` agent writes exactly what Meta's VCGen agent writes. Rejected: unframed invariants (the WP/Hoare certificate would differ from the VCGen one, breaking the P1 comparison); rejected: referencing `LHL.Vcgen.Frame` (outside the wp and hoare arm scopes, `docs/PROTOCOL.md:106`).

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]

### D-M3-4 Residual tactics fixed per method

WP: `first | wp_eval_omega | omega | simp_all`; Hoare: `first | hoare_simp_omega | hoare_arith | omega | simp_all`. HANDOVER §8 gives the WP list for both; `wp_eval_omega` lives in `LHL.WP.WPHelpers`, outside the hoare arm, so a Hoare proof using it fails LHL's check C7.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}

### D-M3-5 Candidates filtered by execution in ELPI, retried in Lean

lean-elpi v0.4.6 has no builtin that runs a Lean tactic from ELPI (`lib/elpi/lean.ltac.elpi` only has `intro`, `exact`, `apply` and combinators), so ELPI cannot backtrack on a residual goal that `omega` rejects. Candidates are filtered on what can be decided without a proof: loop count, and invariants false on a concrete run (decidable invariants only). As built, the run is a Lean-side interpreter over LHL's own `evalExpr`/`evalBExpr` that records loop heads (`LambdaHoare/Candidates.lean`), compiled once per goal, rather than the ELPI execution layer: the domain (scalars in `-2..3`, arrays of their declared size up to 3) has hundreds of entry states, each a separate ELPI query otherwise. Survivors are tried in Lean with `saveState`/`restore`. Rejected: adding a `lean.tactic` builtin to lean-elpi (a change to a sibling repository; revisit if the Lean loop dominates `bench/results/M3.json`).

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {note: "candidate-list extension"}
- motivated_by:: [[decisions#Refutation search with harvested constants]] {weight: secondary}

### D-M3-6 Arm check reuses LHL's check C7

`#lh_arm_check` reimplements the constant walk of `grade/LhlCheck.lean:206` over a theorem, with `LambdaHoare.*` counted as the submission's own, and reads `arms/<arm>.json`. Rejected: running `lhl-check` on every test (needs task templates, which are M5).

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}

```mermaid
sequenceDiagram
    participant U as theorem x_ok := by lh_hoare cert:=x.cert
    participant T as LambdaHoare/Hoare.lean (Lean)
    participant E as elpi/lh_hoare.elpi (ELPI)
    participant K as Lean kernel
    U->>T: goal LHL.Hoare.ProgramProvable S P
    T->>E: reflected Cmd bodies, Annots, Q
    loop per command, c₂ before c₁
        E->>E: clause per HoareP ctor; pi s\ P s = t solves leaf P and seq R
    end
    E->>T: term (programProvable_of_specs …) + residual goals
    T->>T: lean.infer check; residuals by hoare_simp_omega | hoare_arith | omega | simp_all
    T->>K: closed term
    K-->>U: theorem (axioms audited, #lh_arm_check hoare)
```

### Representative clause and the term it emits

```elpi
% HoareP.seq — Hoare/Hoare.lean:L124
lh.hoare (app {{LHL.Cmd.seq}} [C1, C2]) Q P Pf :-
  lh.hoare C2 Q R Pf2,                     % R : term -> term, solved inside C2
  lh.seq-post R Q Q1,                      % Q1 e = SeqPost R Q e
  lh.hoare C1 Q1 P Pf1,
  lh.assn R RL,                            % RL = fun _ {{LHL.State}} R
  Pf = {{ @LHL.Hoare.HoareP.seq _ _ _ _ _ lp:{{RL}} _ lp:{{Pf1}} lp:{{Pf2}} }}.

% HoareP.lassign — Hoare/Hoare.lean:L84
lh.hoare (app {{LHL.Cmd.lassign}} [X, E]) Q P Pf :-
  pi s\ P s = {{ ∃ v, LHL.evalExpr lp:{{E}} lp:{{s}} = .ok v ∧
                      lp:{{Q}} (.ok (LHL.State.updLocal lp:{{s}} lp:{{X}} v)) }},
  lh.assn P PL,
  Pf = {{ @LHL.Hoare.HoareP.lassign _ _ lp:{{X}} lp:{{E}} lp:{{PL}} lp:{{Q}} (fun _ h => h) }}.
```

For `"i" ::= 1 ;; WHILE (V "i" <? G "n") body` in `arrayMax` it emits (implicit arguments elided):

```lean
HoareP.seq (R := fun σ => maxInv σ₀ σ ∧ σ.glob = σ₀.glob)
  (HoareP.lassign (P := fun σ => ∃ v, evalExpr (.lit 1) σ = .ok v ∧
      SeqPost (fun σ => maxInv σ₀ σ ∧ σ.glob = σ₀.glob) Q (.ok (σ.updLocal "i" v)))
    (fun _ h => h))
  (HoareP.whileDo (fun _ h => h) ?guard ?body ?exit)
```

The `R` comes from the `whileDo` clause (the framed invariant); the `P` of `lassign` from unification; `?guard`, `?exit` and the body's strengthening are residual goals.

## Risks / Trade-offs

- **Proof terms too large or slow to check** → D-M3-2 sharing; `let` for repeated states; S3 numbers decide whether evaluation facts are `rfl` or `LHL.Lib.Eval` rewrites; measured per program.
- **Pattern unification fails** (an assertion meets a non-pattern `M (f σ)`) → clauses always solve under a fresh `pi` state before applying; a failure is a structured error naming the rule, never a silent `True`.
- **Frames make invariants differ from Meta's Hoare proofs** → the frame is exactly VCGen's, so certificates match Meta's VCGen arm, which is the comparison P1 makes.
- **LHL helper names change** → pinned commit; `scripts/list-lhl-names.py` checks `ite_bw`, `strengthen`, `WpD.ite_cases`, `programProvable_of_specs`.
- **`searchProg` has no spec in LHL** → `searchSpec`/`findSpec` in `tests/Specs.lean`, reviewed by the human before `searchProg` counts.

**Measurements** (`bench/results/M3.json`, one record per program × method): elaboration time, kernel check time, heartbeats, proof-term size (`Expr.size` after `instantiateMVars`), residual goals and which tactic closed each, inferred assertions by rule (`seq`, leaf, `ite`), certificate entries (contracts, invariants, cuts), candidates tried, and `chain 3…7`: inferred assertions and rule applications (linear), residual goals and full term size (`2^(n+1)`, one goal per path without cuts).

## Agent-facing design

An LLM (or a person) writes only `certs/<prog>.lean`: contracts and loop invariants, optionally candidate lists; never an intermediate assertion. Everything else is mechanical. Each failure prints one block (or one JSON object with `set_option lh.errors.json true`):

```text
lh_hoare: failed
  rule:  HoareP.whileDo — Hoare/Hoare.lean:L133 (premise: exit)
  at:    main / while1
  cert:  arrayMax.cert.main.invs[0]
  goal:  σ : State, hI : maxInv σ₀ σ ∧ σ.glob = σ₀.glob, hb : … = .ok false ⊢ (∀ v ∈ …, v ≤ σ.lv "m") ∧ …
  tried: hoare_simp_omega, hoare_arith, omega, simp_all
  doc:   docs/proof-layer.md#loop-invariants
```

Each test file (`tests/WP.lean`, `tests/Hoare.lean`, `tests/Cert.lean`) holds one program per section and checks alone with `lake env lean` in seconds; certificates are one file per program.
