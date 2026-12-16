# λHoare — handover plan (v2)

> **λHoare** (`lambda-hoare`): Hoare logic as clauses — run it, search it, prove it.
> A λProlog (lean-elpi) companion to Meta's Leanified Hoare Logic, and a Rust verifier built the
> same way. ELPI does the work; the Lean kernel checks every result.

Author: Volodymyr Pavlyshyn (Volland) · v1 drafted 2026-12-16 · **v2 2026-12-16**, after a design
review · Status: project start

This file is the plan of record. Every choice below is recorded, with its alternatives and reasons,
in `tg.md/decisions.md`; this file names each decision in *italics*. When the two disagree, the
decision record wins and this file is fixed. v1 is in git history. Section 13 is the `CLAUDE.md`,
section 14 the first prompt.

What changed from v1: ELPI now builds proof terms itself (v1: it drove Lean tactics); the Hoare
method moves into M3 as the paper's thesis; certificates are LHL `Annots` in Lean (v1: `.lhc.elpi`);
a second track verifies real safe-Rust crates through a semantics written as an LF signature; two
spikes (S5, S6) and two papers were added; the three open questions of v1 §9 are answered.

---

## 1. Mission

Meta released **Leanified Hoare Logic (LHL)** on 2026-12-14 (arXiv 2612.19763). LHL is a small
imperative language (procedures, global scalars and arrays, unbounded integers, BitVec operators,
`havoc`/`assume`/`assert`, early `return`, no heap) with a trusted big-step semantics in Lean 4 and
four proof methods — opsem, Hoare, WP, VCGen — each proved sound and complete against it. An LLM
agent writes the proofs; the kernel checks them. Meta measured which method makes the agent's work
easiest on three benchmarks (Textbook-83, SVD-100, CLIB-106).

λHoare restates the semantics and the logics as **λProlog clauses running inside Lean via
lean-elpi**. One relational definition gives three things:

1. **Run it.** The clauses interpret programs; they are tested against LHL's verified interpreter.
2. **Search it.** Backtracking over inputs and `havoc` values finds counterexamples; each becomes a
   kernel-checked `¬ LHL.Holds spec prog`.
3. **Prove it.** Backward rule application builds the proof term of the method's own judgment.
   Higher-order unification infers every intermediate assertion, so the creative input shrinks to
   loop invariants and contracts — a *certificate*, from a human or an LLM.

Then the same machinery is pointed at **Rust**: a semantics of safe Rust (Charon's LLBC) written as
an LF signature in ELPI and exported to Lean, a translator in ELPI clauses, and proof rules over it.

## 2. Main ideas (the thesis)

- **Where λProlog earns its place is the logic, not the syntax.** LHL programs have almost no
  binders; LHL's *proof rules* are full of them. Assertions are functions on states; `∀σ`, `∀v`
  (havoc), `∀ex` (calls) are universal premises; contracts are hypotheses; WpD.seq's `M` and
  HoareP.seq's `R` are intermediate assertions an agent must otherwise write by hand. In ELPI these
  are λ-terms, `pi` goals, `=>` clauses and logic variables solved by pattern unification
  (`P σ = t` with σ bound gives `P := λσ. t`). Lean's `apply` cannot do the last: the unknown sits
  under an implication, not in an equation.
- **ELPI builds proof terms; Lean only checks.** One ELPI clause per rule of `BigStep` (39),
  `WpD` (17), `HoareP` (15) emits that constructor. Evaluation facts are closed by `rfl`; residual
  arithmetic goes to `omega`/`simp`.
- **Certificates are data.** Loop invariants and contracts are LHL's own `Annots`, written in
  Lean, with no cuts (a cut is a join assertion, which λHoare infers; decided 2026-12-16). The `lh`
  agent in our experiment writes what Meta's VCGen agent writes minus cuts; only who proves the
  verification conditions differs. That isolates the claim.
- **For Rust, the LF layer earns its place through certified derivations.** LLBC itself is mostly
  first-order (no `let`, closures become structs, `match` arms do not bind; locals and loans are
  numbered), so binders matter mainly for symbolic values in proofs (R3). What LF adds is a
  semantics written once as a signature, mode/totality checking, and ELPI derivations exported
  as kernel-checked certificates.

## 3. Trust principles (do not break)

- **Track A (LHL):** LHL's `LHL/Core.lean` at the pinned commit is the only trusted semantics (for M6 also `concurrency/LHLConc/Syntax.lean` and `Semantics.lean`, marked TRUSTED by LHL).
  λHoare adds no trusted code. Statements mention only `LHL.*` and the program/spec under test.
  A proof for a method is a term of that method's judgment and avoids the constants the method
  forbids in LHL's `arms/*.json`. — *Two layers in ELPI over the LHL kernel*; constraints *LHL is
  the only trusted semantics*, *Results stay comparable with Meta's*.
- **Track B (Rust):** the Lean file lean-elpi exports from the LLBC LF signature, plus a small
  hand-written statement file (`Safe`, `Contract`, `FnHolds`, which LF cannot express), is the
  trusted semantics; both are committed and reviewed like `Core.lean`. ELPI search, the translator and the
  proof rules are untrusted. — constraint *Rust semantics is the exported signature*.
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`,
  `native_decide`, `implemented_by` tricks or new `axiom`s. Rust `std` and `unsafe`-using
  dependencies are *assumed contracts*: hypotheses in the theorem statement, never axioms.
- **Honesty:** "not refuted" never means "correct". A Rust theorem is about the program under our
  semantics, conformance-tested against `rustc` and Miri — say so. Never weaken a spec to make a
  proof pass; spec changes need the human.
- **The reference wins.** On disagreement with LHL's `Interp` (Track A) or `rustc`/Miri (Track B),
  fix the clauses and add a regression test.

## 4. Non-goals

- Meta's **Cert** (CompCert C / ProofCert) and **Flight** (LLM-generated semantics). Related work.
- `unsafe` Rust (needs a UB memory model; deferred research). Real-crate features beyond safe Rust.
- Mathlib. LHL, lean-elpi and λHoare build on core Lean 4.35 only.
- `native_decide` in accepted proofs.
- LLMs inside the library. LLMs only produce certificates; any driver lives in `bench/` or `scripts/`.
- Paid API runs: there is no budget (*LLM runs inside a Pro subscription*).
- Arithmetic decision procedures in ELPI (CHR linear arithmetic): `omega` already does it.

## 5. Dependencies

### 5.1 LHL — `facebookresearch/leanified-hoare-logic` @ `1cd8c69c00f9295cbe2bd82861cafbd2684ea480`

- Toolchain `leanprover/lean4:v4.35.0`, no dependencies, package `LHL` (`lakefile.toml`).
- `LHL/Core.lean` (660 lines, trusted): `Var`/`GVar`/`GAVar`/`PName`; `Expr`, `BExpr`, `Cmd`;
  `Fault` (7 kinds); `evalExpr`/`evalBExpr`/`evalArgs`; `Exit`; `inductive BigStep (F : ProcTable)
  : Cmd → State → Except Fault Exit → Prop` (39 constructors); `Safe`, `Spec`, `Holds`,
  `IsEntryState`, `Contract`, `ProcHolds`.
- `LHL/Interp/*`: fuel interpreter `run`, `run_sound`, `bigStep_iff_run`, `mkEntry`,
  **`not_holds_of_runRefutes`** (M2 is built on it); `Interp/Fast.lean`.
- `LHL/WP/WP.lean`: `inductive WpD (F) (Γ : Contracts) : Cmd → (Exit → Prop) → State → Prop`
  (17 rules; `seq` takes `M : Assn`, `whileDo` takes `I : Assn`), `ProgramProvable`;
  `WPHelpers.lean` (1893 lines, tactics `wp_step`, `wp_while`, `wp_eval_omega`, …).
- `LHL/Hoare/Hoare.lean`: `inductive HoareP (F) (Γ) : Assn → Cmd → (Exit → Prop) → Prop`
  (15 rules; `seq` has an implicit `R`), `SeqPost`, `LoopPost`, `ProgramProvable`.
- `LHL/Vcgen/Vcgen.lean`: `ACmd`, `Inv := State → State → Prop`, **`ProcAnn`
  (`spec`, `invs`, `cuts`, `arity`)**, **`Annots := List (PName × ProcAnn)`** — our certificate
  type; loops and conditionals numbered in pre-order; goal markers `Lbl`/`At`/`Hyp`/`Join`.
- `LHL/WfCheck.lean`: well-formedness of programs.
- `tasks/` (`manifest.jsonl`), `refs/` (reference proofs, e.g. 9 Textbook WP proofs),
  `arms/*.json` (scope and `proof_forbidden_constants` per method), `grade/` (`LhlElab`,
  `LhlCheck`), `runner/lhlrun` (agent harness; Anthropic `messages` wire supported).
- `concurrency/` (`LHLConc`): small-step `CStep`, `CHolds`, rely-guarantee rules; parallel
  quicksort and Dijkstra's on-the-fly GC (coarse and fine). Used in M6.
- Grading: a submission sits between `-- !task @start` and `-- !task @end`; imports cannot change;
  exactly one of `_ok`/`_not_ok` is provable.

### 5.2 lean-elpi — `Volland/lean-elpi` @ `v0.4.6`

- `require «lean-elpi» from git "https://github.com/Volland/lean-elpi" @ "v0.4.6"`, `import Elpi`.
- Commands `elpi_program`, `elpi_accumulate`, `#elpi`, `elpi_tactic`, `elpi_command`, `elpi_db`;
  tactics `pred solve i:goal, i:list argument, o:list goal.`; `{{ … }}` quotations; library
  `lean.ltac.*`; builtins `lean.infer`, `lean.whnf`, `lean.defeq`, `lean.elab`, `lean.mk_mvar`,
  `lean.pp`, `lean.env.find`, `lean.add_decl`.
- Type bridge: `deriving Elpi`, `elpi_extern`. Integers are unbounded Lean `Int`.
- **LF layer** (`#lf` files): `lf_signature`, `lf_export`, `lf_certify`. Signatures with binders
  export as scope-indexed Lean inductive families with explicit contexts (*Well-scoped export with
  explicit contexts* in lean-elpi); `examples/lf/StlcExport.lean` passes the kernel with no axioms.
  v0.4.6 also has `#mode`, `#total`, `#worlds`/`#block`, `#bridge` (Lean `Nat` functions) and
  `#given`.
- Rust, Python and Node bindings over one native library (used by `cargo lh`).
- House conventions: `tg.md/` typed graph (`tg check`, `tg ontology check`), `openspec/` changes,
  `@tg:` annotations, `CHANGELOG.md`, Apache-2.0.

### 5.3 Charon (Track B)

Charon (Aeneas project) extracts borrow-checked, structured MIR as **LLBC** JSON, with types and
monomorphisation resolved when run with `--monomorphize` and `?`, ranges and overflow checks desugared to explicit asserts. Pinned
to one version and one nightly toolchain. Spike S5 checks it on three functions and checks that
unknown attributes (`#[lh::…]`) survive into the output.

## 6. Naming

| Context | Name |
|---|---|
| Display / README / site / papers | **λHoare** |
| Repository | `Volland/lambda-hoare` (*One repository at Volland/lambda-hoare*) |
| Lake packages | `lambda-hoare` (root), `lambda-hoare-rust` (`rust/`) |
| Lean namespaces | `LambdaHoare`, `LambdaHoare.Rust` |
| ELPI predicates | `lh.` (Track A), `lh.rs.` (Track B) |
| ELPI files | `elpi/lh_*.elpi`, `rust/elpi/lh_rs_*.elpi` |
| Tactics | `lh_refute`, `lh_wp`, `lh_hoare`, `lh_vcgen`, `lh_opsem` |
| Rust crates | `cargo-lh` (binary `cargo lh`), `lh-spec` (attributes) |
| Site | a section of volland.github.io |

Never use `lhoare` or `LHL*` in public names.

## 7. Architecture

### 7.1 Layers

```
             ┌──────────────────────────── untrusted ────────────────────────────┐
 certificate │ LHL Annots (invariants, contracts; no cuts) ← human / LLM         │
             │ + λHoare candidate lists (tried by backtracking)                   │
 program     │ reflect: Lean `LHL.Program` term ─► ELPI AST                       │
             │ execution layer (first-order):  lh.eval, lh.bigstep, lh.search    │
             │ proof layer (higher-order):     lh.wp, lh.hoare, lh.vcgen, lh.opsem│
             │   assertions = λ-terms · ∀ = pi · contracts = => · M, R = unif vars│
             └──────────────┬─────────────────────────────────────────────────────┘
                            ▼ emits constructor terms of BigStep / WpD / HoareP,
                            ▼ residual arithmetic goals → omega / simp
             ┌──────────── trusted: Lean kernel + LHL/Core.lean ────────────────┐
             │ theorem … : LHL.WP.ProgramProvable S P  /  ¬ LHL.Holds S P       │
             └──────────────────────────────────────────────────────────────────┘

 Track B:  Rust crate ─cargo lh─► Charon LLBC JSON ─ELPI translator clauses─► LLBC term
           lh.rs.* proof layer ─► certificate over the exported LLBC semantics
           trusted: Lean kernel + exported LLBC signature;  std = assumed-contract hypotheses
```

### 7.2 Decisions (full text in `tg.md/decisions.md`)

| Id | Decision | Replaces |
|---|---|---|
| D1 | LHL is the semantics of record for Track A, pinned, never copied as trusted | v1 D1 |
| D2 | Mirror rule by rule: one ELPI clause per `BigStep`/`WpD`/`HoareP` constructor and per `evalExpr` case, headed `% <Ctor> — <File>.lean:L<n>`; a script checks coverage | v1 D2 |
| D3 | *Two layers in ELPI over the LHL kernel*: first-order execution layer (finite states `st globals arrays locals`, default 0), higher-order proof layer that builds proof terms | v1 D3, D6 |
| D4 | Reflection: Lean programs are read with `{{ }}` + `lean.whnf`; try `deriving Elpi` for LHL types first (S2), else hand-written `lh_reflect.elpi` | v1 D4 |
| D5 | Refutations go through LHL's verified interpreter (`LHL.Interp.not_holds_of_runRefutes` + `decide`/`rfl`); explicit `BigStep` derivations only if S3 shows kernel reduction too slow, and only in the opsem arm (the others forbid `LHL.BigStep.*`) | v1 D5 |
| D6 | *Refutation search with harvested constants* | v1 §9 Q2 |
| D7 | *Certificates are LHL Annots in Lean files*, plus candidate lists | v1 D8, §5.4 |
| D8 | Benchmark compatibility by export: tactics can print the term or script they built; a driver splices it into LHL task templates and runs `lhl-elab`/`lhl-check` | v1 D7 |
| D9 | *Rust scope is real crates*, *Safe Rust with std as contract hypotheses* | new |
| D10 | *Charon front end with an ELPI translator* | new |
| D11 | *Prusti-style contracts with a Lean escape hatch* | new |
| D12 | *Rust semantics as an LF signature on LLBC* (gated by S6) | new |
| D13 | *Two tracks and two papers*; *One repository at Volland/lambda-hoare* | v1 §6 |
| D14 | *P1 evaluates both without and with an LLM*; *LLM runs inside a Pro subscription* | new |
| D15 | House style: `tg.md/`, `openspec/`, `@tg:` annotations, `CHANGELOG.md`, Apache-2.0, NOTICE crediting LHL (Meta, Apache-2.0) and ELPI | v1 D9 |

### 7.3 Repository layout

```
lambda-hoare/
├── HANDOVER.md  CLAUDE.md  README.md  CHANGELOG.md  LICENSE  NOTICE
├── lean-toolchain                 leanprover/lean4:v4.35.0
├── lakefile.lean                  requires LHL @1cd8c69, lean-elpi @v0.4.6
├── LambdaHoare.lean
├── LambdaHoare/
│   ├── Reflect.lean               Lean Program ⇄ ELPI AST
│   ├── Run.lean                   #lh_run
│   ├── Refute.lean                lh_refute (M2)
│   ├── Cert.lean                  certificate reading, candidate lists (M3)
│   ├── WP.lean  Hoare.lean        lh_wp, lh_hoare (M3)
│   ├── Vcgen.lean  Opsem.lean     lh_vcgen, lh_opsem (M4)
│   ├── Export.lean                print the built proof as Lean text (M5)
│   └── Conc/                      conc-opsem search, conc-rg (M6)
├── elpi/                          lh_ast, lh_eval, lh_bigstep, lh_search, lh_reflect,
│                                  lh_wp, lh_hoare, lh_vcgen, lh_opsem, lh_conc (.elpi)
├── tests/                         Mirror, Differential, Refute, WP, Hoare, Vcgen, Axioms (.lean)
├── certs/                         *.lean certificates (LHL Annots) for examples and benchmarks
├── bench/                         run_lhl_tasks.py, agent adapter (headless Claude Code), results/
├── scripts/                       check-mirror.py, gen-random-programs.py, list-lhl-names.py
├── rust/
│   ├── lakefile.lean              package lambda-hoare-rust, requires ../
│   ├── LambdaHoareRust/           Llbc.lean (exported, trusted), Translate, Proof, Std
│   ├── elpi/                      lh_rs_sig.elpi (#lf signature), lh_rs_translate, lh_rs_proof
│   ├── crates/{cargo-lh, lh-spec} Cargo workspace (stable Rust)
│   └── tests/  examples/
├── paper/{p1, p2}/
├── docs/papers/                   2612.19763v1.pdf (LHL tech report)
├── tg.md/                         overview, decisions, constraints, glossary, changes
└── openspec/                      config.yaml, changes/<milestone>/
```

### 7.4 Certificate format

```lean
-- certs/arrayMax.lean
import LHL
open LHL LHL.Vcgen
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := mainContract,
                invs := [fun σ₀ σ => 0 ≤ σ.loc ⟨"i"⟩ ∧ σ.loc ⟨"i"⟩ ≤ (σ.glob.arrs ⟨"a"⟩).length ∧ …] })]
-- search: λHoare's extension, candidates tried in order
def arrayMax.candidates : List (PName × List ProcAnn) := …
```

Loops and conditionals are numbered in pre-order per procedure, as LHL's VCGen does. ELPI reads
the elaborated value; it never interprets an assertion except to evaluate decidable preconditions
during search. Track B uses an analogous type over the LLBC semantics.

## 8. Milestones

Each milestone is one `openspec/changes/<id>/` (proposal, design, tasks, delta specs). Do not start
the next milestone in a track until the current one's acceptance criteria pass on CI. Track A runs
alone through M3; then the tracks run in parallel; M6 comes last.

### M0 — Spikes (`m0-spikes`, capability `lh-workspace`)

| Spike | Question | Done when |
|---|---|---|
| S1 | Do LHL @1cd8c69 (including the non-default `LHLConc` library) and lean-elpi v0.4.6 build together? Do `lean4checker`, `comparator`, `grind` and `decide +kernel` behave as `tg.md/lean-practices.md` says on Lean 4.35? | `lake build` green; `import LHL`, `import LHLConc` and `import Elpi` in one file; findings in decisions.md |
| S2 | Does `deriving instance Elpi for LHL.Cmd` (and friends) work on another package's types? | A `Cmd` round-trips Lean → ELPI → Lean, or decisions.md says "reflect by hand" |
| S3 | How fast is kernel reduction of `LHL.run` on `arrayMaxBuggy` (`decide`, `rfl`, `decide +kernel`)? And of `rfl` on `evalExpr` facts inside a WpD term? | Times and heartbeats in `bench/results/S3.json`; D5 confirmed or switched |
| S4 | Can `{{ }}` + `lean.whnf` unfold `LHL.Examples.arrayMax` to constructors inside an ELPI tactic? | An ELPI query prints the reflected `Cmd` tree |
| S5 | Does pinned Charon produce LLBC for 3 small safe functions (loop over a slice, `match` on an enum, `&mut` update), keeping `#[lh::…]` attributes? | LLBC JSON committed under `rust/tests/charon/`; attribute finding in decisions.md |
| S6 | Can a small LLBC fragment (`let`, `match` on an enum, `Box`, `&mut`) be an `#lf` signature, exported, with one program proved safe in the kernel? | Kernel-checked theorem, axiom-clean; else decisions.md switches Track B to a hand-written Lean deep embedding |

### M1 — Execution layer (`m1-execution-layer`, `lh-exec`)

`lh_ast.elpi` (all Core syntax and values), `lh_eval.elpi` (evalExpr/evalBExpr incl. short-circuit,
faults, BitVec: unsigned `a % 2^w`, signed `a.bmod (2^w)`), `lh_bigstep.elpi` (one clause per
constructor; havoc from an oracle list or enumerated), `#lh_run prog [inputs]`,
`scripts/check-mirror.py`, `tests/Differential.lean` (12 LHL examples + ~200 random programs from
`gen-random-programs.py`, same oracle as `LHL.run`).
Acceptance: mirror check passes; 100% differential agreement; every mismatch has a regression test.

### M2 — Refutations (`m2-refutations`, `lh-refute`)

`lh_search.elpi` with the D6 domain; precondition filtering (ELPI evaluation of decidable
connectives, else Lean `decide`, else a clear refusal); `lh_refute` builds
`LHL.Interp.not_holds_of_runRefutes (n := …) (hs := …) …` and closes the side condition by `decide`/`rfl`;
failure messages report domain and fuel, never correctness.
Acceptance: `arrayMaxBuggy`, `svBug`, `divProg`, `noValProg` refuted; all 23 negative Textbook
tasks refuted, those with undecidable postconditions (e.g. `kadaneB`) through a hand-written witness
proof (`lh_refute using tac`), counted separately; axiom-clean; counts in `bench/results/M2.json`.

### M3 — Proof layer: WP and Hoare (`m3-proof-layer`, `lh-proof-layer`, `lh-certificates`, `lh-wp`, `lh-hoare`)

`tg.md/architecture/wp-rules.md` and `hoare-rules.md` list every WpD/HoareP rule and helper lemma.
`lh_wp.elpi`, `lh_hoare.elpi`: one clause per rule emitting the constructor; intermediate
assertions as unification variables; `whileDo` invariants and call contracts from the certificate;
candidate lists by backtracking; residual goals go to a closer fixed per method and drawn only
from that method's scope (`wp_eval_omega` is WP-only and fails the Hoare arm's scope check).
LHL gives `searchProg` no `Spec`: the one M3 writes needs the human's review before it counts. Entry points: `theorem x_ok : LHL.WP.ProgramProvable S P := by lh_wp cert:=x.cert`, and
the same for `LHL.Hoare.ProgramProvable`.
Acceptance: `arrayMax`, `factProg` (recursion via contract), `clampProg`, `searchProg` proved in
both methods; the Hoare proofs take only invariants and contracts (no intermediate assertion in any
certificate); axiom-clean; no `sorry` in `tests/`.

### M4 — VCGen and opsem (`m4-vcgen-opsem`, `lh-vcgen`, `lh-opsem`)

VCGen: ELPI computes the conditions of `annot c invs cuts` and checks them against LHL's generator `LHL.Vcgen.vcj` by
definitional equality, then discharges them. Opsem: proofs of `Holds` built from `BigStep` via the
WP-style derived rules, without `WpD`. Same four programs, axiom-clean, forbidden constants
respected per method.

### M5 — Benchmarks (`m5-benchmarks`, `lh-bench`)

`Export.lean` prints the built proof as Lean text within the method's scope; `bench/run_lhl_tasks.py`
splices it into LHL task templates and runs `lhl-elab`/`lhl-check`. Without an LLM: certificates
from `refs/` or by hand; per method: tasks solved, certificate size vs Meta's full proof,
heartbeats, and how often unification found the Hoare intermediate assertions unaided. With an LLM:
a headless-Claude-Code adapter (read/write task folder + one `check` command enforcing 25 checks),
61 positive Textbook tasks (84 at the pinned commit; the paper's Textbook-83 has 60) × {`lh`, WP, Hoare, VCGen} × 1 sample, Sonnet, throttled within Pro
limits; negatives and opsem cite Meta's results; SVD-100 optional.
Acceptance: numbers reproducible with one command per part; README states the scope and that the
harness differs from `lhlrun`.

### M6 — Concurrency (`m6-concurrency`, `lh-conc`)

conc-opsem: backtracking over interleavings of `LHLConc` runtime terms to find concurrency bugs,
refutations through LHL's concurrent semantics. conc-rg: rely-guarantee proof terms with contracts,
rely and guarantee from the certificate. Targets: `parallelQuickSort`, `gcCoarse`.

### R1 — LLBC semantics (`r1-llbc-semantics`, `rs-semantics`, `rs-conformance`)

Grow the S6 fragment to safe LLBC (the LLBC semantics of Ho & Protzenko, ICFP 2022, and the symbolic semantics of Ho, Fromherz &
Protzenko, ICFP 2024): values,
places, loans and borrows, `Box`, ADTs, `match`, loops, calls, panics as faults. Exported Lean file
committed and reviewed. An interpreter in ELPI; conformance against `rustc` and Miri on generated
inputs.

### R2 — Translator and contracts (`r2-rust-translator`, `rs-translator`, `rs-contracts`)

ELPI clauses, one per LLBC JSON form, each naming the Charon constructor; `cargo lh` (stable Rust,
lean-elpi Rust binding) runs Charon, the translator and Lean; `lh-spec` crate
(`requires`, `ensures`, `old`, `result`, `forall`, `exists`, `requires_lean`, `ensures_lean`);
specs translated with the same name mapping. Attributes that expand to nothing never reach
Charon, so S5 chooses how specs reach the translator: a registered tool attribute Charon keeps,
an expansion into a marker item Charon extracts, or reading the source with `syn`.

### R3 — Rust proof rules (`r3-rust-proof-rules`, `rs-proof`)

WP/Hoare-style rules over the LLBC semantics, proved sound in Lean; `lh_rs_proof.elpi` builds
their proof terms with the M3 machinery; Rust certificates (invariants, contracts) in Lean.

### R4 — std contracts and case studies (`r4-std-contracts`, `rs-std-contracts`)

A reviewed library of assumed contracts for the `std` API used (Vec, slices, Option/Result,
integer ops), each conformance-tested against real `std`; theorems take them as hypotheses and
reports list them; 2–3 real safe crates verified end to end.

### Papers

- **P1** (after M5): "Hoare logic as clauses": λProlog proof search over LHL, intermediate
  assertions by higher-order unification, measured against Meta's methods.
- **P2** (after R4): a safe-Rust semantics as an LF signature, certified through lean-elpi.
- Blog post "Meta's LHL in N clauses"; an Elpi-book chapter "LLMs produce certificates, λProlog
  elaborates, Lean checks"; a site section on volland.github.io.

## 9. Verification rules (every milestone)

- No accepted proof contains `sorry`, `admit`, `native_decide`, `implemented_by` tricks or new
  axioms; `tests/Axioms.lean` runs `#print axioms` on every exported theorem under `#guard_msgs`.
- Statements mention only `LHL.*` (or the exported LLBC definitions) and the program/spec under
  test; Rust statements list their assumed contracts as hypotheses.
- Mirror and translator disagreements: the reference wins, plus a regression test.
- "Not refuted" never means "correct"; reports say so.
- Each milestone ends with `lake build`, `lake test`, `python3 scripts/check-mirror.py` (from M1),
  `cargo test`/`clippy` (Track B), `openspec validate --strict`, `tg check`, `tg ontology check`,
  `tg trace <capability> --gaps`, and a `CHANGELOG.md` entry.

## 10. Tooling and environment

- `elan` with `leanprover/lean4:v4.35.0`; Python 3.11+ (standard library); `tg`; `openspec` 2.4.
- Track B: Rust stable for the crates, Charon's pinned nightly behind a subprocess, Miri.
- CI (GitHub Actions): job A runs `lake build && lake test && python3 scripts/check-mirror.py &&
  tg check`; job B runs the `rust/` build, `cargo test`, conformance; cache `.lake` and `~/.cargo`.
- A local clone of LHL for grepping is fine; the build uses the pinned Lake dependency.
- LLM experiments run only through headless Claude Code on the owner's Pro plan.

## 11. Risks

| Risk | Mitigation |
|---|---|
| `deriving Elpi` fails on external LHL types | Hand-written reflection (S2 decides) |
| Kernel reduction of `run` or of `rfl` evaluation facts too slow | Explicit `BigStep` derivations from ELPI (S3 decides); smaller states |
| Proof terms built in ELPI too large | Measure in S3/M3; share subterms with `let`; fall back to tactic scripts for big bodies |
| `pre`/`post` not decidable | Search filters by ELPI evaluation or Lean `decide`, else refuses clearly |
| LHL helper names change upstream | Pinned commit; `scripts/list-lhl-names.py` fails CI when a used name disappears |
| LF layer young (checkers exist since v0.4.6 but are little used at this scale) | S6 gate; fallback to a hand-written Lean deep embedding of the same LLBC semantics |
| Charon nightly and LLBC format churn | Pin version; S5; translator clauses name their constructor so a diff shows what moved |
| Wrong assumed `std` contract makes a theorem vacuous | One reviewed library; conformance tests against real `std`; listed in every report |
| Pro usage limits slow the LLM runs | Throttled queue over weeks; reduced scope (61 tasks × 4 methods) |
| Harness differs from Meta's `lhlrun` | Same adapter for every method; compare methods, not absolute numbers |
| Name confusion with Meta's LHL | Naming rules (§6); README credits LHL clearly |
| LHL's `LICENSE` opens with "not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models"; M5's LLM run evaluates a model on LHL tasks | Settle before M5: ask Meta, or limit P1 to the no-LLM evaluation (which evaluates λHoare, not a model) |

Open questions for the human: concurrency details (after M3), paper venues and timing (after M3).

## 12. Definition of done for v0.1 (M0–M3)

- `lake build` and `lake test` green on CI from a clean clone, no Mathlib.
- The ELPI execution layer mirrors 100% of `BigStep` constructors and agrees with LHL `Interp`.
- All 23 negative Textbook programs refuted; at least 4 correct programs proved in both WP and
  Hoare, the Hoare ones with invariants and contracts only; all axiom-clean.
- Spikes S5 and S6 recorded, with Track B's route confirmed or switched.
- README, `tg.md/overview.md`, `tg.md/decisions.md` written; NOTICE credits LHL and ELPI.

## 13. `CLAUDE.md`

The repository's `CLAUDE.md` holds the agent rules (λHoare section) above the generated typed-graph
block. Keep the two in step with §3 and §9 of this file.

## 14. First prompt to paste into Claude Code

```text
You are starting the λHoare project. Read HANDOVER.md (v2) fully, then CLAUDE.md, then run
`tg ontology` and read tg.md/decisions.md and tg.md/constraints.md.

Do milestone M0 only (openspec change m0-spikes, spikes S1–S6 in §8):
1. Create the Lake project `lambda-hoare` (toolchain leanprover/lean4:v4.35.0), requiring LHL from
   github.com/facebookresearch/leanified-hoare-logic at commit
   1cd8c69c00f9295cbe2bd82861cafbd2684ea480 and lean-elpi v0.4.6, and the `rust/` sub-package
   skeleton (Lake package lambda-hoare-rust and an empty Cargo workspace).
2. Run S1–S4 (Track A) and S5–S6 (Track B). Record each outcome as a decision or an amendment in
   tg.md/decisions.md, timings in bench/results/, and tick the tasks in
   openspec/changes/m0-spikes/tasks.md.
3. Adjust openspec/changes/m1-execution-layer and r1-llbc-semantics to what the spikes showed.
4. Run tg check, tg ontology check and openspec validate --all --strict.
5. Stop and report: what worked, what failed, what you changed in the plan, and any question that
   needs my answer. Do not start M1 or R1.
```
