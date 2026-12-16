## Why

LHL's proof rules are full of binders: assertions are functions on states, `∀σ`/`∀v` premises are universal, contracts are hypotheses, and `WpD.seq`'s `M`, `HoareP.seq`'s `R` and the precondition `P` of every leaf rule are intermediate assertions that Meta's Hoare agent writes by hand. In λProlog they are logic variables of type `term -> term`, solved by higher-order pattern unification under `pi`. So the creative input to a proof shrinks to loop invariants and contracts, given as LHL's own `LHL.Vcgen.Annots`, and ELPI builds the whole `WpD`/`HoareP` derivation itself. It adds no trusted code: Track A's trust base stays LHL's `Core.lean` plus the Lean kernel.

**Track:** A. **Milestone:** M3. **Depends on:** `m0-spikes` (S1 build, S2 reflection, S3 kernel cost of `rfl` evaluation facts inside a `WpD` term, S4 `{{ }}` + `lean.whnf` unfolding), `m1-execution-layer` (reflection, `lh.eval`, `lh.bigstep`, used to filter certificate candidates), `m2-refutations` (search domain reused by the filter).

## What Changes

- `elpi/lh_wp.elpi`: one clause per `LHL.WP.WpD` constructor (17), each emitting that constructor; `WpD.seq`'s `M` solved under `pi`.
- `elpi/lh_hoare.elpi`: one clause per `LHL.Hoare.HoareP` constructor (15); `R` and leaf preconditions solved under `pi`; conditionals through `LHL.Hoare.ite_bw`, the entry state through `LHL.Hoare.strengthen`.
- `elpi/lh_cert.elpi` and `LambdaHoare/Cert.lean`: read a certificate (`Annots`) and a candidate list (`List (PName × List ProcAnn)`), frame invariants as LHL's VCGen does, filter candidates by execution, retry survivors.
- Tactics `lh_wp` and `lh_hoare` (`LambdaHoare/WP.lean`, `LambdaHoare/Hoare.lean`) proving `LHL.WP.ProgramProvable S P` and `LHL.Hoare.ProgramProvable S P`; residual goals go to a per-method tactic list (`wp_eval_omega`, `hoare_simp_omega`, `omega`, `simp_all`).
- `#lh_arm_check <arm> <thm>` (`LambdaHoare/ArmCheck.lean`): LHL's grader check C7 (`grade/LhlCheck.lean:40`) over our theorems, reading `arms/<arm>.json`.
- `tg.md/architecture/wp-rules.md`, `hoare-rules.md`; `scripts/check-mirror.py` extended to the proof layer.
- Certificates `certs/{arrayMax,factProg,clampProg,searchProg}.lean`; `tests/{WP,Hoare,Cert,ArmCheck,Axioms}.lean`; `bench/results/M3.json`.

## Capabilities

### New Capabilities
- `lh-proof-layer`: the shared higher-order ELPI machinery that turns rules into proof terms, the mirror check, residual goals, arm check and error format.
- `lh-certificates`: certificates as LHL `Annots`, invariant framing, candidate lists, and the measure that no intermediate assertion is ever in one.
- `lh-wp`: the `lh_wp` tactic for `LHL.WP.ProgramProvable`.
- `lh-hoare`: the `lh_hoare` tactic for `LHL.Hoare.ProgramProvable`.

## Decisions

- [[decisions#Two layers in ELPI over the LHL kernel]]: realized here (the proof layer).
- [[decisions#Certificates are LHL Annots in Lean files]]: realized here, including candidate lists.
- [[decisions#P1 evaluates both without and with an LLM]]: supplies its extra measure (intermediate assertions inferred unaided).
- [[constraints#LHL is the only trusted semantics]] binds every theorem.
- [[constraints#Results stay comparable with Meta's]] binds every proof to its method's judgment and arm.

design.md proposes six new decisions to record in `tg.md/decisions.md` before code.

## Impact

- tg.md sections touched: `changes#M3 — Proof layer: WP and Hoare` (status, decisions realized), `glossary#Intermediate assertion`, `glossary#Certificate`, `glossary#Proof layer`, `decisions` (six new sections), new `architecture/wp-rules.md`, `architecture/hoare-rules.md`.
- Binding edges: both constraints above `constrains` [[decisions#Two layers in ELPI over the LHL kernel]]; nothing `contradicts` it.
- Requirements added: 24 across `lh-proof-layer`, `lh-certificates`, `lh-wp` and `lh-hoare`, listed in `specs/`; for example `openspec:lh-certificates#Certificates hold only invariants and contracts` and `openspec:lh-hoare#Hoare intermediate assertions by unification`.
- Trust base: none touched. ELPI, the tactics and the certificates are untrusted; LHL is pinned and unmodified.
- M4 (`m4-vcgen-opsem`) reuses the certificate reader, the arm check and the error format; R3 reuses the driver.

## Out of scope

VCGen and opsem (M4); export of proof text into LHL task templates (M5); concurrency (M6); total correctness (LHL has none); arithmetic decision procedures in ELPI; LLM drivers; `ProcAnn.arity := false` (refused with an error); weakening any specification. LHL gives `searchProg` no `Spec`; the one this change writes (`tests/Specs.lean`, `searchSpec`, `findSpec`) needs the human's review before its theorems count.
