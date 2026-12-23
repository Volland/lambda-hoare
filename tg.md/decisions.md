---
type: Decision
---
# Decisions

Choices made for λHoare, with their reasons and the alternatives rejected. Each amends the plan in `HANDOVER.md` where it says so.

## Two layers in ELPI over the LHL kernel

ELPI does as much of the work as possible, in two layers, while LHL's `Core.lean` stays the only trusted semantics and the Lean kernel checks everything.

- motivated_by:: [[constraints#LHL is the only trusted semantics]] {weight: primary}
- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: secondary}
- motivated_by:: [[glossary#Intermediate assertion]] {note: "the HO-unification thesis of the paper"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Amends HANDOVER D3 and D6.

The **execution layer** (run, search) mirrors `evalExpr` and `BigStep` with a first-order AST and finite states, for speed. The **proof layer** (WP, Hoare, VCGen) is higher-order: assertions are λ-terms, `∀σ`/`∀v` premises are `pi` goals, contracts are `=>` hypotheses, and intermediate assertions are logic variables solved by higher-order pattern unification. ELPI emits the constructor terms of `BigStep`, `WpD` and `HoareP` itself, rather than driving Lean's `apply`. Evaluation facts are closed by `rfl`, and only residual arithmetic goals go back to Lean (`omega`, `simp`).

<option id="companion" outcome="rejected">

ELPI as a first-order mirror that only drives Lean tactics (HANDOVER as written). It is the simplest option, but it shows nothing λProlog adds over Prolog and gives the paper no thesis.

</option>

<option id="two-layers" outcome="chosen">

First-order execution and a higher-order proof layer that builds proof terms, over an unchanged trusted base.

</option>

<option id="independent" outcome="deferred">

A λProlog-native HOAS semantics, certified through the lean-elpi LF layer and proved adequate to LHL. It adds a second semantics to trust or relate, against the "one trusted semantics" argument of LHL §3. Kept as possible later research.

</option>

<option id="arith-in-elpi" outcome="deferred">

A CHR linear-arithmetic solver in ELPI that emits proof terms, so Lean only kernel-checks. It would duplicate `omega` and add nothing to the Hoare-logic story.

</option>

<consequence kind="good">

The certificate for every method shrinks to loop invariants and contracts: ELPI infers the intermediate assertions that Meta's agent writes by hand in the Hoare arm.

</consequence>

<consequence kind="good">

lean-elpi's ELPI integers are Lean `Int` (`Elpi/Core/Term.lean`), unbounded like LHL's, so the execution layer has no overflow mismatch: the HANDOVER §9 risk on ELPI `int` is closed.

</consequence>

<consequence kind="risk">

Proof terms built in ELPI may be large, and kernel checking of `rfl` evaluation facts may be slow on big programs. Spike S3 must measure it.

</consequence>

## Rust scope is safe-subset panic freedom with contracts

λHoare's Rust sub-module proves that functions in a safe-Rust subset never panic and meet the contracts written on them, by translating them into LHL programs.

- motivated_by:: [[constraints#LHL is the only trusted semantics]] {weight: primary, note: "no heap model, so no structs-with-Box or trait objects"}
- motivated_by:: [[glossary#Panic freedom]] {weight: secondary}

Status: superseded, 2026-12-16, by [[decisions#Rust scope is real crates]]. Extended HANDOVER §2, which had no Rust scope.

The subset: integers and fixed-width integers, arrays, slices and `Vec` used as arrays, `&mut` as in/out parameters, loops, `if`/`match` on integers, and calls including recursion. Contracts are `requires`/`ensures` written on the Rust function. It lives in its own Lake package, so the core never depends on Rust tooling.

<option id="panic-only" outcome="rejected">

Panic freedom without contracts. Too weak for a paper claim and for real libraries, whose interesting properties are functional.

</option>

<option id="contracts" outcome="chosen">

Panic freedom plus functional contracts on the same subset.

</option>

<option id="real-crates" outcome="deferred">

Structs, enums, `Box`, generics, trait objects. Needs a heap and pointer model that LHL lacks, so it would break the single trusted semantics.

</option>

<consequence kind="risk">

A theorem is about the LHL image of the Rust function, not the Rust function itself: the translation is outside the kernel's view and needs its own evidence.

</consequence>

## Charon front end with an ELPI translator

Rust functions reach λHoare through Charon's LLBC JSON and a set of ELPI clauses, one per LLBC form, that build the program in the target Rust semantics; conformance tests against `rustc` back the translation.

- motivated_by:: [[decisions#Rust scope is real crates]] {weight: primary, note: "retargeted from LHL when the scope widened"}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {weight: secondary, note: "as much as possible in ELPI"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn.

Charon is pinned to one version and one nightly toolchain. Each translator clause names in a comment the LLBC constructor it handles, as the semantics mirror does for `BigStep`. A `cargo lh` driver runs the clauses through lean-elpi's Rust binding. Every verified function has a conformance test: the compiled Rust (and Miri) and our semantics' interpreter, on the same random inputs, must agree (a panic matches a fault, results match results).

<option id="charon-elpi" outcome="chosen">

Charon LLBC, translated by ELPI clauses.

</option>

<option id="stable-mir" outcome="rejected">

A custom `rustc` driver over `stable_mir`: we would redo borrow-checked structuring and desugaring that Charon already does.

</option>

<option id="syn" outcome="rejected">

Source parsing with `syn`: no types, no desugaring of `?`, ranges or overflow checks.

</option>

<option id="rust-translator" outcome="rejected">

The translator written in Rust: works, but leaves ELPI out of the part of the pipeline where a clause-per-construct reading also documents the translation.

</option>

<consequence kind="risk">

Charon needs a pinned nightly and its LLBC format changes between versions. Spike S5 tries it on three small functions before the design is fixed.

</consequence>

## Prusti-style contracts with a Lean escape hatch

Rust contracts are `#[lh::requires(e)]` and `#[lh::ensures(e)]` attributes over Rust boolean expressions, with `old`, `result`, `forall` and `exists`, plus `#[lh::requires_lean("…")]` / `#[lh::ensures_lean("…")]` for raw Lean.

- motivated_by:: [[decisions#Charon front end with an ELPI translator]] {weight: primary, note: "specs share the image's variable mapping"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Amended in R2: the attributes are written `#[lh_spec::requires(..)]` and read from Charon's output ([[decisions#Contracts reach Charon as registered tool attributes]]); contracts become `Spec`s ([[decisions#Contracts read numbers through views in the statement file]]).

A crate `lh-spec` makes the attributes compile with plain `rustc`. Attributes that expand to nothing are gone before Charon runs, so spike S5 chooses how specs reach the translator: a registered tool attribute that Charon keeps, an expansion into a marker item Charon extracts, or `cargo lh` reading the source with `syn`. The ELPI translator turns spec expressions into Lean assertions over the Rust image's state, with the same name mapping it uses for the code. Raw Lean is elaborated by Lean and never read by ELPI.

<option id="prusti-attrs" outcome="chosen">

Prusti-style attributes over Rust expressions, translated by ELPI clauses, plus a raw-Lean escape hatch.

</option>

<option id="sidecar-lean" outcome="rejected">

Sidecar Lean specs over the image's state: the most expressive, but they leak the translator's naming and layout to whoever writes the spec.

</option>

<option id="foreign-spec" outcome="rejected">

Creusot's Pearlite, Verus `spec` or Prusti's own crate: adopting their semantics (ghost code, prophecies) for a shallow-Prop target that does not need them.

</option>

<consequence kind="risk">

Specs may never reach Charon's output. Spike S5 tests the three routes; the `syn` route always works but reads specs outside Charon's name resolution.

</consequence>

## Rust scope is real crates

The Rust sub-module verifies real safe-Rust crates: structs, enums, `Box`, references, generics and traits, for panic freedom and Prusti-style functional contracts.

Amended in R2: generics and traits as monomorphic instances only ([[decisions#Generics through Charon's monomorphisation]]).

- supersedes:: [[decisions#Rust scope is safe-subset panic freedom with contracts]] {reason: "user chose the wider scope"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn.

LHL has no heap, pointers or data types, so the Rust image cannot be an LHL program. The Rust sub-module needs its own deep-embedded semantics, chosen in a separate decision. The LHL part of λHoare is unchanged.

<consequence kind="bad">

The Rust sub-module no longer inherits LHL's trusted base or its soundness theorems: its semantics and proof rules must be written, reviewed and proved sound here.

</consequence>

## Rust semantics as an LF signature on LLBC

The trusted Rust semantics is an LF signature written in ELPI with HOAS binders, modelled on Aeneas's formal LLBC semantics, and exported by lean-elpi as scope-indexed Lean inductive families.

- motivated_by:: [[decisions#Rust scope is real crates]] {weight: primary}
- motivated_by:: [[decisions#Charon front end with an ELPI translator]] {weight: secondary, note: "LLBC in, LLBC semantics: the translator stays thin"}
- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Gated by spike S6.

LLBC is mostly first-order (no `let`, closures become structs, `match` arms do not bind, locals and loans are numbered), so HOAS binders serve symbolic values in proofs (R3) rather than the program syntax; the gain from LF is one signature with mode and totality checking whose derivations become certificates. lean-elpi's well-scoped export turns the signature into Lean inductive families with explicit contexts, and ELPI derivations become kernel-checked certificates through `lf_certify`. Spike S6 encodes a small fragment (`let`, `match` on an enum, `Box`, `&mut`), exports it and proves one small program safe in the kernel; if it fails, the fallback is a hand-written Lean deep embedding of the same LLBC semantics.

<option id="lf-llbc" outcome="chosen">

LF signature in ELPI, exported to Lean, content from Aeneas's LLBC semantics (Ho and Protzenko, ICFP 2022; symbolic semantics Ho, Fromherz and Protzenko, ICFP 2024).

</option>

<option id="lean-deep" outcome="deferred">

A hand-written Lean deep embedding in Meta's style, mirrored rule by rule in ELPI. The fallback if S6 fails.

</option>

<option id="aeneas-shallow" outcome="rejected">

Aeneas's shallow translation to pure Lean functions: puts the translator in the trusted base (the criticism of LHL §3) and needs Mathlib.

</option>

<option id="minirust" outcome="rejected">

MiniRust as the content: more authoritative, but lower level than Charon's output, still moving, and further from the translator's input.

</option>

<consequence kind="risk">

The lean-elpi LF layer is young: `#mode`, `#total` and `#worlds` exist since v0.4.6 but are little used at this scale, and proof rules and their soundness proofs sit over a generated encoding.

</consequence>

Amended 2026-12-17 by R1 (owner's decision to proceed, with review of the trusted files): the signature has no LLBC-level binders ([[decisions#Locals and loans are numbered]]), and an opaque call the trace does not answer ends in `o_env` ([[decisions#Calls without a body read an external trace]]).

## Safe Rust with std as contract hypotheses

The Rust sub-module covers safe Rust only. Standard-library functions and dependencies that use `unsafe` enter as assumed contracts: hypotheses in the theorem statement, never axioms.

- motivated_by:: [[decisions#Rust scope is real crates]] {weight: primary}
- motivated_by:: [[glossary#Assumed contract]]
- motivated_by:: [[constraints#LHL is the only trusted semantics]] {weight: secondary, note: "same axiom audit: no new axioms"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn.

A theorem about a crate function reads `(assumed contracts of Vec::push, …) → Safe …`, as LHL's CLIB benchmark states `ProcHolds` hypotheses for callees. Every report lists the assumed contracts it relied on. Safe Rust has no aliased mutation, so the memory model is a heap of owned values with LLBC-style loans.

<option id="safe-only" outcome="chosen">

Safe Rust, with `std` and `unsafe`-using dependencies as contract hypotheses.

</option>

<option id="with-unsafe" outcome="deferred">

Safe Rust plus `unsafe` blocks: needs a UB memory model (Tree Borrows, provenance, alignment) in the LF signature, and Charon covers raw pointers only in part. Later research.

</option>

<consequence kind="risk">

A wrong assumed contract makes a theorem vacuous or misleading. Assumed contracts are reviewed, kept in one library, and conformance-tested against the real `std` like the translator: [[decisions#Contracts are data over trace events]], [[decisions#std conformance by recorded events]].

</consequence>

## Two tracks and two papers

λHoare runs as two tracks over shared ELPI proof machinery: Track A on LHL, comparable with Meta, and Track B on Rust. Each track ends in its own paper. Track A goes first through its proof layer (M3).

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]] {weight: primary, note: "Rust is now a sub-project of its own size"}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Replaces the milestone list of HANDOVER §6.

Track A: M0 spikes (S1–S6), M1 execution layer, M2 refutations, M3 proof layer (WP and Hoare together), M4 VCGen and opsem, M5 the three benchmarks through Meta's grader, M6 concurrency (conc-opsem, conc-rg). Track B (`lambda-hoare-rust`): R1 LLBC LF signature with Miri conformance, R2 Charon translator and `cargo lh`, R3 Rust proof rules and soundness, R4 `std` assumed contracts and 2–3 crate case studies. After M3 the tracks run in parallel; M6 comes last. Paper P1 (λProlog for Hoare-style proof search on LHL) after M5; paper P2 (Rust semantics as an LF signature) after R4. Cert and Flight from Meta's blog stay out of scope.

<option id="one-paper" outcome="rejected">

One combined paper: its two contributions (proof search measured against Meta, a Rust semantics as an LF signature) need different evaluations and audiences.

</option>

## P1 evaluates both without and with an LLM

Paper P1 reports a deterministic result with no LLM, and a same-model agent comparison on Meta's own harness.

- motivated_by:: [[decisions#Two tracks and two papers]] {weight: primary}
- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[glossary#Intermediate assertion]] {note: "the measure only λHoare can give"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Budget settled by [[decisions#LLM runs inside a Pro subscription]].

Without an LLM: certificates taken from Meta's reference proofs or written by hand; per method, the share of tasks solved, the certificate size against Meta's full proof, and the kernel heartbeats. With an LLM: a new arm `lh`, where the agent writes only a certificate and gets ELPI's failure reports; Meta's methods are rerun with the same Claude model through the same harness (see [[decisions#LLM runs inside a Pro subscription]], which replaced `lhlrun`), one sample per task as in the paper; measures are Meta's own (solved within k checker calls, tokens, seconds). Textbook first (84 benches at the pin: 61 `ok`, 23 `not_ok`; the paper reports 83 and 60), SVD-100 if the budget allows. The LLM half is gated by [[decisions#LHL's license limits P1 to the no-LLM evaluation]]. An extra measure: how often higher-order unification infers the Hoare method's intermediate assertions unaided.

<option id="deterministic-only" outcome="rejected">

Only the no-LLM result: reproducible, but does not show that an LLM finds the certificate more easily.

</option>

<option id="llm-only" outcome="rejected">

Only the agent comparison: model-dependent and costly, with no result that holds whatever the model.

</option>

## LLM runs inside a Pro subscription

There is no API budget: P1's LLM runs use Claude Code in headless mode under the owner's Claude Pro subscription, throttled to stay inside its usage limits.

- motivated_by:: [[constraints#No paid API budget]] {weight: primary}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn.

An adapter runs `claude -p` with tools limited to reading and writing the task folder and one `check` command, which calls Meta's grader and enforces the 25-check budget. Token use is read from `--output-format json`. A queue runs a few tasks a day. Every method, Meta's and `lh`, goes through the same adapter, and the paper states that it replaces `lhlrun`. Scope: the 61 positive Textbook tasks (84 tasks at the pinned commit, 61 `ok` and 23 `not_ok`; the paper reports 83 and 60), four methods (`lh`, WP, Hoare, VCGen), one sample per task, a Sonnet model in the agent. The 23 negative tasks and opsem cite Meta's results; SVD-100 is optional.

<option id="lhlrun-api" outcome="rejected">

Meta's `lhlrun` on the paid API: the strongest comparison, but needs an API budget (about $700–1,400 for two families) that does not exist.

</option>

<option id="api-credits" outcome="rejected">

Monthly API credits from a Max, Ultra or Team plan: not available on Pro.

</option>

<consequence kind="bad">

The harness differs from Meta's, so absolute numbers are not directly comparable with the paper's; only the comparison between methods run through the same adapter is.

</consequence>

## One repository at Volland/lambda-hoare

Both tracks live in one repository, `Volland/lambda-hoare`: Track A as the root Lake package, Track B under `rust/` as its own Lake package plus a Cargo workspace. The site is a section of volland.github.io.

- motivated_by:: [[decisions#Two tracks and two papers]] {weight: primary, note: "shared proof layer and trust rules written once"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Answers HANDOVER §9 open question 1.

Layout: `LambdaHoare/` (package `lambda-hoare`), `rust/LambdaHoareRust/` (package `lambda-hoare-rust`, requiring the root), `rust/crates/{cargo-lh, lh-spec}`, `paper/{p1, p2}/`, one `tg.md/` and one `openspec/`. The site's sources live in `site/` (static HTML, vector logo, mini book, German legal pages); it is served at `lhoare.lean4knowledge.com`, a subdomain of the owner's lean4knowledge.com (decided 2026-12-16); volland.github.io/lambda-hoare/ redirects there (the repository's project Pages site), and the earlier copy in Volland.github.io was removed. CI runs the tracks as separate jobs so Charon's nightly never blocks Track A. Track B may move to its own repository once its interface to the proof layer settles.

<option id="two-repos" outcome="deferred">

Separate `lambda-hoare` and `lambda-hoare-rust` repositories: cleaner releases, but the shared proof layer would need cross-repo version pinning while it still changes fast.

</option>

<option id="own-domain" outcome="rejected">

Revisited 2026-12-16: a subdomain of lean4knowledge.com was taken instead of a project domain, so no new domain is bought.

A domain of its own, or lean4knowledge.com, for the site: worth it only once both papers are out.

</option>

## Certificates are LHL Annots in Lean files

A certificate is a value of LHL's own `LHL.Vcgen.Annots` type (per procedure: contract, loop invariants and conditional cuts in pre-order), written in a `.lean` file and read by ELPI through reflection.

- motivated_by:: [[decisions#P1 evaluates both without and with an LLM]] {weight: primary, note: "the lh agent writes the same object as Meta's VCGen agent"}
- motivated_by:: [[constraints#Results stay comparable with Meta's]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Replaces the `.lhc.elpi` draft of HANDOVER §5.4 and answers HANDOVER §9 open question 3: the format is LHL's, so it is stable.

For search, λHoare adds one extension type of its own: candidate lists per procedure (`List (PName × List ProcAnn)`), tried in order by backtracking. For the Hoare method, the two-state `Inv` is used with the entry state fixed; ELPI infers all intermediate assertions. Track B defines an analogous certificate type over the LLBC semantics, with the same shape.

<option id="lhc-elpi" outcome="rejected">

ELPI fact files with `{{ }}` Lean quotations (HANDOVER draft): a format of our own to version and number, and harder for an LLM to write than Lean.

</option>

<option id="annots" outcome="chosen">

LHL's `Annots` in Lean, plus a λHoare candidate-list extension.

</option>

Track B uses the analogous type `RsAnnots` over the LLBC state: [[decisions#Rust certificates have the shape of LHL Annots]].

## Certificates hold no cuts

Every λHoare tactic refuses a certificate whose `cuts` holds a `some` entry; `lh_vcgen` passes `[]` as LHL's cuts. Rust certificates (`FnAnn`) have no `cuts` field.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {note: "amends it: the cuts field stays empty"}
- motivated_by:: [[glossary#Intermediate assertion]] {weight: primary, note: "a cut is a join assertion, which λHoare infers"}
- motivated_by:: [[decisions#P1 evaluates both without and with an LLM]] {note: "the measure intermediate_in_cert: 0 must be meaningful"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Answers review finding M-5 (`openspec/reviews/2026-12-16-all.md`). M6's rely-guarantee certificates are λHoare's own type and are not covered; their sequence cut stays open.

<option id="refuse" outcome="chosen">

Refuse `some` cuts in every λHoare certificate, so the paper's claim that certificates hold no intermediate assertion is checked by construction.

</option>

<option id="use" outcome="rejected">

Read cuts as join assertions. That contradicts the proof-layer rule that intermediate assertions are never read from a certificate and weakens the P1 measure.

</option>

<option id="ignore" outcome="rejected">

Accept and ignore cuts: a certificate would then carry content that silently has no effect.

</option>

## Unanswered opaque calls are environment outcomes

An opaque call whose trace head does not answer it (empty, or naming another function or arguments) ends in `o_env`, which `Safe` admits; it is not `f_stuck`.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]] {note: "amends it: one new outcome and rule"}
- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]] {weight: primary, note: "otherwise FnHolds is false for every function that calls std"}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Answers review finding C-1 (`openspec/reviews/2026-12-16-all.md`); trusted change to the planned `lh_rs_sig.elpi` and `Statement.lean`, in `openspec/changes/r1-llbc-semantics/`. Non-vacuity is kept: the quantified traces always include one that answers each call, and an answer outside the contract may be a panic.

<option id="env" outcome="chosen">

A distinct outcome `o_env` for an unanswered call, admitted by `Safe`, with `push2_holds` and `¬ FnHolds [] push2` as regression theorems.

</option>

<option id="stuck" outcome="rejected">

`f_stuck` on a mismatched head (the R1 draft): `TraceOk` admits traces whose head names another function, so `FnHolds` would be false for every function with an opaque call.

</option>

## Refutation search with harvested constants

`lh_refute` enumerates initial values and havoc choices from a small range plus constants taken from the program and spec and BitVec width boundaries, smallest first, with fuel raised step by step.

- motivated_by:: [[glossary#Refutation]] {weight: primary}

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Answers HANDOVER §9 open question 2.

Default domain: integers `-3..3`; every integer constant in the program or spec, and that constant ±1; for BitVec operations of width w: `0`, `±1`, `2^(w-1)-1`, `-2^(w-1)`, `2^w-1`; array lengths `0..4`. Candidates are ordered by total absolute value, so the first counterexample is a minimal one. Fuel is `LHL.Interp.run`'s `n`, which bounds the height of the derivation rather than a step count; it deepens up to a configurable bound, under a 10-second wall-clock limit per goal; both are configurable per call. `pre` is evaluated in ELPI when it reflects into decidable connectives over evaluated expressions, else Lean `decide`s it; if neither works, `lh_refute` stops and says the precondition is not decidable. A failed search reports the domain and fuel searched and never claims the program is correct.

<option id="small-domain" outcome="rejected">

Only `-3..3` and lengths `0..3` (HANDOVER draft): finds Textbook bugs, misses SVD bugs that need a program constant or an overflow boundary.

</option>

## Workspace pins confirmed by S1

LHL @1cd8c69 and lean-elpi v0.4.6 build together on Lean 4.35.0 with no Mathlib, and one file imports both. Clean build: 60 s on an M-series laptop.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]
- motivated_by:: [[constraints#LHL is the only trusted semantics]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Spike S1 (`spikes/S1/Imports.lean`, `bench/results/S1.json`).

The pins are by commit for LHL and by tag for lean-elpi; lean-elpi `v0.4.6` is commit `707b20012b03c309941873e00ccb87d131f572de`, and `scripts/check-pins.py` fails if the tag ever moves. No file of LHL is copied or patched.

<option id="pin" outcome="chosen">

`require LHL from git … @ "1cd8c69…"` and `require «lean-elpi» from git … @ "v0.4.6"` in `lakefile.lean`.

</option>

<option id="vendor" outcome="rejected">

Vendoring LHL would copy `Core.lean` into the trusted code of this repository.

</option>

## Reflection of LHL syntax by hand

LHL syntax is reflected into ELPI by hand-written clauses in `elpi/lh_reflect.elpi`, over a type-prefixed AST (`elpi/lh_ast.elpi`), because `deriving instance Elpi` clashes on LHL's short constructor names.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Spikes S2 and S4 (`spikes/S2/`, `spikes/S4/`, `bench/results/S2.json`, `S4.json`). Needs an update of `openspec/changes/m1-execution-layer` (AST constructor names).

Derivation works for the name structures (`Var`, `GVar`, `GAVar`, `PName`) but fails on the operators: the derived ELPI constants are the bare constructor names, so `IntBinOp.div` and `BvUnOp.not` hit ELPI builtins (`div`, `not`), `IntUnOp.neg`/`BvUnOp.neg` collide with each other, and `IntCmpOp.eq` hits `eq`. lean-elpi has no renaming option (`Elpi/Lean/Marshal.lean:232`). `spikes/S2/Derive.lean` pins those errors.

The hand-written route reads a Lean term with `lean.whnf` (spike S4), so `LHL.Notation`, definitions and literal encodings unfold away: `Int.ofNat`/`Int.negSucc` become ELPI ints, and `(-1 : Expr)` stays `e.iun iu.neg (e.lit 1)` as in Lean. All 12 example programs round-trip, checked by `lean.defeq` and by `#guard` with `DecidableEq` (85–168 ms each).

<option id="derive" outcome="rejected">

`deriving instance Elpi for LHL.Cmd, …`: the constructor names clash.

</option>

<option id="by-hand" outcome="chosen">

One reflect and one reify clause per constructor, headed `% <Type>.<ctor> — Core.lean:L<n>`, over AST constructors prefixed by type (`e.lit`, `b.and`, `c.seq`, `ib.add`, `bb.add`, …).

</option>

<consequence kind="good">

The reflected tree is the kernel's view of the program, not a printed form: no parser, no `Repr` strings.

</consequence>

<consequence kind="risk">

A quotation such as `{{@List.nil}}` leaves its universe level unassigned and silently fails `lean.defeq`. The reify clauses take list and pair heads at a concrete level (`{{@List.nil Nat}}`), and a regression test pins it.

</consequence>

## Refutations by kernel decide confirmed by S3

D5 stands: refutations go through `LHL.Interp.not_holds_of_runRefutes`, with the side condition closed by kernel reduction, which costs well under 0.1 s on the textbook cases.

- motivated_by:: [[constraints#Results stay comparable with Meta's]]
- motivated_by:: [[decisions#Refutation search with harvested constants]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Spike S3 (`spikes/S3/`, `bench/results/S3.json`).

On `arrayMaxBuggy` with arrays of length 1, 4 and 16, `decide +kernel` takes 10–28 ms, `decide` 14–56 ms and `rfl` 15–58 ms; fuel beyond what the run needs costs nothing (fuel 100 and 1000 time the same). Fuel 10 is too little for length 16: the run is out of fuel, `runRefutes` is `false`, and all three tactics fail, as they must. `rfl` closes `evalExpr` premises of `WpD.lassign` over a symbolic state, 3 ms for one step and 14 ms for ten.

M2 uses `decide +kernel` by default and picks fuel from the search's own run, plus a margin. Explicit `BigStep` derivations are not needed; they would be usable only in the opsem arm anyway, since `arms/wp.json`, `hoare.json` and `vcgen.json` forbid every `LHL.BigStep.*` constant.

<option id="kernel-decide" outcome="chosen">

`not_holds_of_runRefutes … (by decide +kernel)`.

</option>

<option id="bigstep-derivations" outcome="rejected">

Explicit `BigStep` derivations: not needed by the numbers, and forbidden in three of four arms.

</option>

## Contracts reach Charon as registered tool attributes

Contracts are written `#[lh_spec::requires(..)]`/`#[lh_spec::ensures(..)]`; the `lh-spec` macro re-emits them as `#[cfg_attr(lh_verify, lh::requires(..))]`, and Charon keeps them in the LLBC item metadata as `Unknown { path, args }`.

- motivated_by:: [[decisions#Prusti-style contracts with a Lean escape hatch]]
- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Spike S5 (`rust/tests/charon/`, `bench/results/S5.json`), Charon 0.1.343 on nightly-2026-11-25 (`rust/charon-version`). Needs an update of `openspec/changes/r2-rust-translator`.

The crate opts in with `#![cfg_attr(lh_verify, feature(register_tool))]` and `#![cfg_attr(lh_verify, register_tool(lh))]`; `cargo lh` runs Charon with `--rustc-arg=--cfg=lh_verify`. A normal stable build never sees the attributes. Findings the translator must respect: the macro route reverses the order of the attributes and drops `source_text`, so contracts are matched by path, never by position; the LLBC JSON is hash-consed (`{"Deduplicated": n}` refers back to `{"Value": [n, …]}`); `bump`'s `*x += 1` becomes an `add_with_overflow` call and an `Assert` statement with `check_kind: Overflow(Add)` whose failure is `panic(panic_const_add_overflow)`. Extraction of the three functions takes 1.5 s cold.

<option id="tool-attr" outcome="chosen">

Registered `lh::` tool attributes under `cfg(lh_verify)`, written through the `lh-spec` macro.

</option>

<option id="macro-expands-to-nothing" outcome="rejected">

An `lh-spec` macro that expands to the bare item: the contract never reaches Charon.

</option>

<option id="doc-text" outcome="deferred">

`#[doc = "lh::requires(..)"]`: it does reach LLBC as `DocComment`, but as free text to parse. Kept as the fallback if a future Charon drops unknown attributes.

</option>

<option id="s5-syn" outcome="rejected">

Reading contracts with `syn` at Charon's spans: not needed, since the attributes survive.

</option>

## LLBC semantics as an environment-style LF signature

S6 confirms the LF route for Track B with one constraint on its shape: binders are evaluated environment-style (`pi x\ binds x V -> eval … (F x) …`), never by substitution, which the export cannot express.

- motivated_by:: [[decisions#Rust semantics as an LF signature on LLBC]]
- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. Spike S6 (`rust/spikes/S6/Llbc.lean`, `bench/results/S6.json`). Needs an update of `openspec/changes/r1-llbc-semantics`.

The fragment (i32, `Opt`, `Box`, `&mut` into a heap, `let`, `match`, panics) exports to 19 inductive families with 87 constructors in 0.2 s. `lf_certify` proves `reset (Opt::Some(Box::new(5)))` evaluates to `ok vnone` (4 ms, no axioms). The all-outcomes theorem, that every derivation ends in `ok vnone`, is proved by `cases` on the exported families with a 25-line inversion tactic (axioms: `propext`).

Limits found: a premise `eval (F V) R` is "a higher-order variable applied to a non-variable", outside the exportable fragment; binder positions must be written as λs (`let E (x\ F x)`); a binder's domain must be its own syntax family; and LF families named `nat` or `lookup` collide with the export's own `Nat` and `Lookup`. Inversion is the slow part: 6.4 s for this five-line program.

<option id="lf-env" outcome="chosen">

LF signature with environment-style binders, exported by `lf_export`.

</option>

<option id="lf-subst" outcome="rejected">

Substitution semantics for `let`: outside the exportable fragment.

</option>

<option id="s6-lean-deep" outcome="deferred">

A Lean deep embedding of LLBC: the fallback had S6 failed; not needed.

</option>

<consequence kind="good">

LLBC is mostly first-order (locals are places, `match` arms do not bind), so the environment shape costs little beyond `let`.

</consequence>

<consequence kind="risk">

Inversion by `cases` grows fast with program size. R3 must not prove all-outcomes theorems by blind inversion; it needs the R3 proof rules (an invariant per loop, a contract per call) and should measure inversion separately.

</consequence>

## Euclidean division and bitwise operators computed in ELPI clauses

The mirror computes LHL's integer division and its BitVec operators in ELPI clauses over unbounded integers, because lean-elpi's `div`/`mod` truncate and ELPI has no bitwise builtins.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]
- motivated_by:: [[constraints#LHL is the only trusted semantics]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. M1 (`elpi/lh_eval.elpi`).

`lh.ediv` turns the truncating `mod` into Euclidean division (`-7 / 2 = -4`, `-7 % 2 = 1`, as `Core.lean:85–88` state). BitVec values are read as `BV.ofVal` reads them: unsigned `a mod 2^w` (`lh.bv.u`), signed through `toInt` (`lh.bv.s`). `and`/`or`/`xor` recurse over the `w` bits, shifts by amounts `≥ w` give `0` or the sign fill, `sdiv`/`srem` truncate the signed readings and wrap. 1000 random expressions agree with `LHL.evalExpr` (`tests/Differential/Random.lean`).

<option id="ediv-builtin" outcome="rejected">

lean-elpi's `div`/`mod`: they are `Int.tdiv`/`Int.tmod` and give `-3` and `-1` on `-7` and `2`.

</option>

<option id="ediv-host" outcome="rejected">

A new host builtin in lean-elpi calling Lean's `Int.ediv` and `BitVec` operations: faster, but it widens the host interface for a few clauses and ties the mirror to a lean-elpi release.

</option>

<option id="ediv-clauses" outcome="chosen">

Clauses over unbounded ELPI integers, held to LHL by the differential suite.

</option>

<consequence kind="risk">

LHL's compiled evaluator panics (`Nat.shiftl`) on shift amounts near `2^64`, so the reference cannot check those cases. The random generator keeps shift amounts at the width boundaries (`0, 1, w−1, w, w+1`, and `2^w−1` for `w ≤ 16`).

</consequence>

## Mirror run, not only BigStep

The ELPI mirror is `run`, LHL's fuel-bounded interpreter, with one clause per `BigStep` constructor that yields `done`. It is not `BigStep` alone, so fuel, the havoc oracle, `blocked` and `out_of_fuel` behave exactly as in `LHL.Interp.run`.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]
- motivated_by:: [[decisions#Refutations by kernel decide confirmed by S3]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. M1 (`elpi/lh_bigstep.elpi`).

A refutation (M2) replays an ELPI run in the kernel through `not_holds_of_runRefutes`, which is stated over `run`. If the mirror only had `BigStep`'s constructors, it would have no fuel and no oracle: `blocked` would be a missing derivation, and a non-terminating loop would be an endless search. Each `done` clause is headed with its `BigStep` constructor and each propagation arm with its `run` case, so `scripts/check-mirror.py` holds both to their source lines. Every step records a `Deriv` node, so a `done` run still reifies into an `LHL.BigStep` term (`elpi/lh_reify.elpi`). Sub-runs are made once and their outcome dispatched, so oracle-mode runs have exactly one solution; the differential suite checks this with `std.findall`.

<option id="mirror-bigstep" outcome="rejected">

Clauses for the 39 `BigStep` constructors only, with fuel added ad hoc: fuel and `blocked` would drift from `run`, and the M2 replay would not be the run the search made.

</option>

<option id="mirror-run" outcome="chosen">

Mirror `run`'s arms, with `BigStep` constructors as the `done` clauses and `Deriv` recording them.

</option>

<consequence kind="good">

`#lh_run`, M2's search and M6's atomic blocks share one predicate, and its outcome is LHL's to the oracle and the fuel: 212/212 programs agree with `LHL.Interp.run`.

</consequence>

## Reified derivations are checked by elaboration

`lh.reify.bigstep` writes a mirror derivation as Lean source for its `LHL.BigStep` term. Lean elaborates it against the expected type and the kernel checks the declaration.

In that source, `rfl` closes the evaluation and lookup premises, and `by decide` closes the bounds premises of `store`.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn. M1 (`elpi/lh_reify.elpi`, `#lh_reify`).

The implicit arguments of a `BigStep` constructor include intermediate states. Those are Lean functions (`State.updLocal σ x v`, `calleeEntry …`) that the first-order mirror does not hold as Lean terms. Elaboration infers them by unification. A wrong `Deriv` node is rejected at that point: a test loads a wrong `ite` clause, and its derivation is refused. Cost: 0.2 s for `svBug`, 0.4 s for `searchProg`, but 158 s for `factProg` with five nested calls (`bench/results/M1.json`). The unifier evaluates `rfl` premises over ever larger state terms, so M2 replays runs through `run` by `decide`, not through reified derivations.

<option id="reify-terms" outcome="deferred">

Build the `BigStep` term directly as a reflected Lean term, carrying a Lean state term next to each ELPI state: no elaboration, but a second mirror of the state updates. Reconsider if M6's atomic blocks need deep derivations.

</option>

<consequence kind="risk">

Deep call chains make reification slow. It is meant for short runs (M6's atomic blocks, the S3 fallback), not for every refutation.

</consequence>

## Spikes stay as the M0 record

`spikes/` stays in the repository after M1, as the evidence of M0's spike results, so the M0 design's plan to delete it does not apply. M1's reflection lives in `LambdaHoare/Reflect.lean` and `elpi/`, and the tests no longer depend on the spikes.

- motivated_by:: [[decisions#Workspace pins confirmed by S1]]

Status: accepted, 2026-12-16, owner Volodymyr Pavlyshyn.

The spike modules verify scenarios of the archived `lh-workspace` capability, and `tests/Axioms.lean` checks the axioms of their theorems. Deleting them would leave those requirements unverified. They cost about 10 s of `lake test`.

## Refutation terms with an explicit entry state

`lh_refute` closes `¬ LHL.Holds S P` with `LHL.Interp.not_holds_of_runRefutes`, given an explicit entry state built from `upd` chains and an `IsEntryState` proof with one case per declared array.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[decisions#Refutation search with harvested constants]]
- motivated_by:: [[constraints#Benchmark refutations see only Core and Interp.Sound]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M2 (`LambdaHoare/Refute.lean`).

`mkEntry` and `not_holds_of_runMain` (`LHL.Interp.Entry`) are outside every arm's import scope, so the term uses only `Init`, `LHL.Core`, `LHL.Interp.Sound` and the program's module. `tests/RefuteScope.lean` audits the constants of all 27 refutations transitively, and the term for `arrayMaxA` checks inside a copy of LHL's WP task template under the template's own imports. `hmain` is `rfl`, `hpre` a fixed `first | trivial | decide | simp … | omega` chain, and the run is replayed by `decide +kernel`, which keeps `Lean.ofReduceBool` out.

<consequence kind="good">

A printed refutation (`lh_refute?`) pastes into any arm's `_not_ok` template unchanged.

</consequence>

## Postcondition witness by decided negation

`bad` is tried in tiers: the decided negation of the post (1), a test of the values the post reads (2), a proof given by `lh_refute using tac` (3). A fault uses `bad := fun _ => false` (tier 0).

- motivated_by:: [[decisions#Refutation search with harvested constants]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M2 (`LambdaHoare/Refute.lean`).

Tier 1 passes the `Decidable` instance it elaborated (after `dsimp` with the spec module's definitions) to both `decide` and `of_decide_eq_true`. Tier 2's `bad` compares the exit's locals, globals, arrays and return value read by the post with their concrete values, and `hbad` is closed by `simp`/`omega`/`decide`. On Textbook-83 the 23 negatives use tier 0 eight times, tier 1 thirteen times, tier 2 once (`naiveMatchB`) and tier 3 once (`kadaneB`, whose `IsMaxSlice` quantifies over unbounded `Nat`s).

For a post with no `Decidable` instance, the search uses a bounded guess (`LambdaHoare.Refute.BDec`: `Nat` quantifiers over `0..7`, `Int` over `-32..32`) to recognise a bad exit. The guess only steers the search and never appears in a proof term: tier 2 or 3 proves the witness, and the kernel checks it.

<option id="witness-elpi" outcome="rejected">

Evaluate the post in ELPI and trust the verdict: an ELPI verdict is not a proof, and the witness must be a Lean term.

</option>

## Refutation search details

Amends [[decisions#Refutation search with harvested constants]]. Ties are broken by fewer and shorter arrays. Free array sizes are bounded by `0..4` and fixed sizes are kept. Fuel is `run`'s `n`, and spec constants are harvested after unfolding the spec module's definitions.

- motivated_by:: [[decisions#Refutation search with harvested constants]] {note: "amends ties, sizes, fuel and spec constants"}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M2 (`elpi/lh_search.elpi`).

Candidates are enumerated level by level, one level per total absolute value of global inputs, array cells and havoc choices. A level that yields nothing jumps to the smallest larger total any value could reach, so `svBug` goes from 3 to 99 in one step. Each candidate runs at fuel 100, 1,000 and 10,000, each capped by `(fuel := N)`, and the emitted `n` is the first level whose run ends. Havoc oracles are enumerated before the run as explicit lists, at most one entry per havoc command when no havoc is under a loop or in a callee, else at most 4; M1's oracle-mode `run` replays them, so the search needs no hook into `lh.havoc.choose`. A run that leaves oracle entries unused is a duplicate of a shorter oracle and is skipped. Ordering by total absolute value makes the first counterexample a minimal one: `svBug` gives `[99]` and `arrayMaxBuggy` gives `n = 1`, `a = [-1]`, as in Meta's hand-written refutations.

## Refutation terms elaborated from source, checked in Lean

ELPI reports the counterexample (entry, oracle, fuel, outcome) and parts of the proof as Lean source. Lean parses and elaborates each candidate term against the goal, and a rejected tier falls through to the next.

- motivated_by:: [[decisions#Reified derivations are checked by elaboration]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M2 (`LambdaHoare/Refute.lean`). Amends the M2 design, which had ELPI check the term with `lean.infer`.

In lean-elpi 0.4.6, `lean.elab` inside ELPI logs an elaboration error to Lean's message log and still succeeds. A term checked in ELPI could therefore be wrong without ELPI seeing it. `elabSrc` elaborates in Lean with `withoutErrToSorry`, restores the state and the message log on failure, and rejects terms with `sorry` or metavariables. The same holds for the Lean deciders of `pre` and `post`, which are elaborated in Lean before ELPI uses them. Kernel replay comes before any witness. If `decide +kernel` does not prove the run's `runRefutes`, the tactic stops with a mirror-disagreement error naming the program, oracle and fuel, and does not try another candidate.

<consequence kind="bad">

Each witness tier costs one elaboration; tier 2 is reached only after tier 1 fails.

</consequence>

## Assertions are ELPI functions over reflected states

An assertion is an ELPI function over a reflected state, applied under `pi`; intermediate assertions are fresh variables solved by pattern unification, and become a Lean `fun σ => …` only when a proof term is printed.

- motivated_by:: [[glossary#Intermediate assertion]] {weight: primary}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`elpi/lh_assn.elpi`, `elpi/lh_wp.elpi`, `elpi/lh_hoare.elpi`).

<option id="lean-mvars" outcome="rejected">

Lean metavariables solved by Lean's unifier: `M σ =?= t` arrives under a binder the elaborator has already instantiated, so Lean fails or picks a constant approximation.

</option>

<option id="wp-calc" outcome="rejected">

Computing the precondition with `simp only [wp_calc, …]`: one VC and no derivation, and WP only.

</option>

Deviation from the design: proof terms are built as Lean source text and elaborated in the goal's context (`elabTermWithHoles`), not as `{ }` quotations, as in M2: quotations elaborate in the query's private state. Residual obligations are named holes (`lhR_<proc>_while<k>_<premise>_<n>`), so a failure is located by its tag.

## Second premise first

In `seq`, ELPI derives the second command before the first, so the intermediate assertion is the residue of `c₂`'s derivation, built once under `pi τ`, before `c₁` needs it.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {note: "proof-term size risk"}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`elpi/lh_wp.elpi` `WpD.seq`, `elpi/lh_hoare.elpi` `HoareP.seq` through `seq_bw`).

<option id="trivial-m" outcome="rejected">

`M := fun τ => WpD F Γ c₂ Q τ`, which re-derives `c₂` once per exit of `c₁`.

</option>

<consequence kind="bad">

On `chain n` (`n` conditionals in sequence, no cut) the derivation is linear in `n`, but the residue is asked at each exit of `c₁`, so the residual goals are one per path, `2^(n+1)`, and the full term and time grow with them. `bench/results/M3.json`, `n = 3…7`: rule applications 18, 22, 26, 30, 34; residual goals 16 to 256; 4 s, 8 s, 29 s, 135 s, 776 s. LHL's own VCGen has the same paths without cuts (`LHL/Examples/Vcgen.lean:247`). λHoare certificates hold no cuts, so this is the price of inferring every intermediate assertion; `bench/results/M3.json` records it.

</consequence>

## Loop invariants framed as in LHL's VCGen

The proof layer conjoins to each certificate invariant the frame of LHL's VCGen, as slot equalities relative to the body's entry state for the slots the body never writes, so one certificate serves WP, Hoare and VCGen.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`elpi/lh_cert.elpi` `lh.frame.slots`, `lh.framed.inv`).

The frame is computed against the whole body, not after the loop: `maxInv` omits `σ.glob = σ₀.glob`, and the frame supplies it for both methods.

## Residual tactics fixed per method

WP closes residual goals with `wp_eval_omega | omega | simp_all`, Hoare with `hoare_simp_omega | hoare_arith | omega | simp_all`, after a fixed normalization; a theorem may add `using tac`, tried last, and its use is reported.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`LambdaHoare/WP.lean`, `LambdaHoare/Hoare.lean`, `LambdaHoare/Proof.lean` `closeResidual`).

The `using` hatch was agreed with the owner: `arrayMax`, `factProg` and `searchProg` need it (list membership and `factorial`'s equations); `svSafe` and `clampProg` do not. The `lh.proof` trace and `bench/results/M3.json` count the goals each tactic closed.

## Candidates filtered by execution, retried in Lean

Candidate certificates are filtered by loop count and by a concrete run of LHL's own `evalExpr`/`evalBExpr` that records loop heads, then tried in Lean in list order with `saveState`, because lean-elpi cannot run a Lean tactic from ELPI.

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {note: "candidate-list extension"}
- motivated_by:: [[decisions#Refutation search with harvested constants]] {weight: secondary}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`LambdaHoare/Candidates.lean`, `LambdaHoare/Proof.lean` `run`).

Deviation from the design: the run is a Lean interpreter over LHL's evaluation functions, compiled once per goal, not the ELPI execution layer: the filter's domain (scalars in `-2..3`, arrays of their declared size up to 3, entries in `-2..2`) has hundreds of entry states. Decidable invariants are compiled with `decide`; an undecidable one is never rejected. Nothing found is reported with the domain and fuel, and no claim about the program.

<option id="lean-tactic-builtin" outcome="deferred">

A `lean.tactic` builtin in lean-elpi, so ELPI could backtrack on a residual goal: a change to a sibling repository.

</option>

## Arm check reuses LHL's check C7

`#lh_arm_check <arm> thm` repeats the constant walk of `grade/LhlCheck.lean:206` over a theorem, reading `arms/<arm>.json`, with `LambdaHoare.*` counted as the submission's own.

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`LambdaHoare/ArmCheck.lean`, `tests/ArmCheck.lean`).

Realized `_simp_N` lemmas belong to whichever imported module realized them first, so a test file imports its arm's scope module first (`LHL.WP.WPHelpers` or `LHL.Hoare.HoareHelpers`), as a graded submission does (`docs/proof-layer.md#arm-imports`). M4 extends the walk's realized-lemma rule, see [[decisions#Realized lemmas count as their definition's]]. `lhl-check` wins any disagreement (M5).

## M3 scenarios amended to the built proof layer

Ten M3 scenarios were amended where the implementation showed them wrong or infeasible as written; no program spec changed and no proof obligation was weakened.

- motivated_by:: [[decisions#Second premise first]] {note: "the chain n measurement"}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M3 (`openspec/changes/archive/2026-12-20-m3-proof-layer/specs/`). On the `site` line, adopted from the first M3 run (`ff21e46` on main) by the owner's decision of 2026-12-20.

The `chain n` scenario now measures linear rule applications and records the `2^(n+1)` residual goals instead of claiming a linear term. The too-weak-invariant example drops `m ∈ a`, because the original (missing `i ≤ n`) is not too weak. The Hoare leaf scenario names `lassign_bw`, the rule as built. Residual goals may keep `evalBExpr` facts for guards ELPI cannot decide. The candidate filter runs in Lean and reports 1-based indices. Three scenarios name the tactic list instead of one tactic, since `using` closes the `arrayMax` exit.

## VCs computed in ELPI, checked by definitional equality against vcj

ELPI mirrors `annotAux`, `vcj` and `rel` clause by clause, keeping LHL's markers, computes each body's conditions and a proof skeleton, and Lean checks the conditions against LHL's `vcj` by definitional equality before any proof is built (D-M4-1).

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {weight: primary}
- motivated_by:: [[constraints#Results stay comparable with Meta's]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M4 (`elpi/lh_vcgen.elpi`, `LambdaHoare/Vcgen.lean`).

The kernel sees `ProgramProvable.intro A invs [] procs main` whose parts are typed by LHL's own definitions. The check runs in Lean (`isDefEq` on the elaborated conditions) rather than through `lean.defeq` inside ELPI: the conditions are printed as Lean source, like every other λHoare term. A mismatch names the first marker path where the two part (`vc mismatch at main/while1/wframe`); a fault-injection option (`lh.vcgen.inject`) keeps that path tested. Evaluation facts ELPI cannot reduce become goals of their own (`okThen_of`), and a returning callee's exit is read through its contract (`retThen_returning`).

<option id="vc-split-in-lean" outcome="rejected">

Calling LHL's `vc_split` in Lean: no ELPI work, so nothing to measure for P1.

</option>

<option id="trust-elpi-vcs" outcome="rejected">

Trusting ELPI's conditions without the check: an ELPI bug would surface as a kernel type error far from its cause, and the reference-wins rule needs a named mismatch.

</option>

## Opsem through a Safe rule library proved by BigStep inversion

`lh_opsem` proves `LHL.Holds` inside the opsem scope from derived rules over `LHL.Safe`, proved by inverting `LHL.BigStep`, and reuses M3's WP clauses to build the terms, so intermediate assertions are inferred as for `lh_wp` (D-M4-2).

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary, note: "opsem scope excludes WpD and Lib.Eval"}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M4 (`LambdaHoare/Opsem/Rules.lean`, `LambdaHoare/Opsem.lean`, `elpi/lh_opsem.elpi`). Built as [[decisions#Opsem rules as an inductive with one soundness theorem]].

<option id="through-wpd" outcome="rejected">

Going through `WpD` and `LHL.WP.programProvable_iff_holds`: outside the opsem scope, and the WP method in disguise.

</option>

<option id="bigstep-iff-run" outcome="rejected">

`bigStep_iff_run` and `simp [run]`: `LHL.Interp.Complete` is out of the opsem scope.

</option>

<option id="raw-casesOn" outcome="rejected">

ELPI emitting raw `BigStep.casesOn` terms per program: huge terms that neither an agent nor a reader can follow.

</option>

## Certificate split for VCGen

`A` is the certificate without `main`'s entry, `invs` are `main`'s and the cuts are `[]`, as in `ProgramProvable.of_main`; invariants stay unframed because `vcj` frames them, so one certificate serves all four methods (D-M4-3).

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {weight: primary}
- motivated_by:: [[decisions#Certificates hold no cuts]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M4 (`LambdaHoare/Vcgen.lean` `annotsOf`).

## Opsem rules as an inductive with one soundness theorem

The opsem rules are the constructors of an inductive `SafeD` with `WpD`'s rules, and one theorem `safe_of` turns a derivation into `LHL.Safe` by induction on `BigStep`, instead of one `safe_*` lemma per command.

- motivated_by:: [[decisions#Opsem through a Safe rule library proved by BigStep inversion]] {weight: primary, note: "how it is built"}
- motivated_by:: [[constraints#Results stay comparable with Meta's]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M4 (`LambdaHoare/Opsem/Rules.lean`), a deviation from design D-M4-2, recorded in the amended `lh-opsem` scenarios.

A loop's `Safe` cannot be derived rule by rule from `Safe` premises: the body's premise has to hold at every iteration, which is an induction on the derivation of the whole loop. With `SafeD`, that induction is done once, in `safe_of`, and the M3 clauses are reused unchanged through a table (`elpi/lh_opsem.elpi`). Each of the 39 `BigStep` constructors is still inverted exactly once, under its own header.

## Realized lemmas count as their definition's

The arm check counts a lemma Lean realizes on demand for a definition (`congr_simp`, `splitter`, `_simp_<n>` and the like) as its definition's when realized in another module, and as the proof's own when realized in the proof's module.

- motivated_by:: [[decisions#Arm check reuses LHL's check C7]] {weight: primary, note: "extends its realized-lemma rule"}
- motivated_by:: [[constraints#Results stay comparable with Meta's]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M4 (`LambdaHoare/ArmCheck.lean` `realizedOf`), a deviation from `grade/LhlCheck.lean:158`.

λHoare's test files import several layers, so `LHL.upd.congr_simp` or `Int.not_lt._simp_2` may be found in `LHL.Lib.Eval` or another layer's module, where a submission importing the arm's scope alone would realize it in its own module. `lhl-check` on an exported submission (M5) wins any disagreement.

## M4 scenarios amended to the built layers

Seven M4 scenarios and requirements were amended to the layers as built; no program spec changed and no proof obligation was weakened.

- motivated_by:: [[decisions#Opsem rules as an inductive with one soundness theorem]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M4 (`openspec/changes/archive/2026-12-20-m4-vcgen-opsem/specs/`). On the `site` line, adopted from the first M4 run (`bb0d81d` on main) by the owner's decision of 2026-12-20.

The opsem rules are named `SafeD.<rule>` with soundness `safe_of`, not `safe_<rule>`; `arrayMax`'s loop applies `SafeD.whileDo` once. The definitional-equality check runs in Lean (`isDefEq`), not `lean.defeq`. The "Invariant not inductive" example now uses a non-inductive invariant (`maxInv` and `m = a[0]`): dropping `m ∈ a`, as first written, leaves an inductive invariant that fails only at the exit. Evaluation facts are goals of their own (`<…>.eval`), and residual goals go through LHL's `vc_gen` and `vc_intros` first.

## LHL's license limits P1 to the no-LLM evaluation

LHL's `LICENSE` says it is not intended for use to "evaluate … ML models", so P1 reports only the no-LLM evaluation, which measures λHoare's tactics, not a model; the LLM evaluation stays built and gated.

- motivated_by:: [[constraints#Results stay comparable with Meta's]]
- motivated_by:: [[decisions#P1 evaluates both without and with an LLM]] {note: "narrows its scope"}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn (HANDOVER §11; confirmed for the `site` line on 2026-12-20). `llm_evaluation: not-permitted`.

`bench/run_lhl_tasks.py llm` reads this section: it starts only when the section is accepted and says `llm_evaluation: permitted`. The adapter, the `check` command and the queue are built and tested with a stand-in `claude` script, so the run can start as soon as Meta permits it; the owner may ask Meta and change the line above.

<option id="ask-meta-first" outcome="deferred">

Ask Meta whether evaluating a model through λHoare's harness on LHL's tasks is permitted, and run the LLM evaluation if it is.

</option>

<option id="run-llm-anyway" outcome="rejected">

Run the LLM evaluation reading the clause as aimed at model development only: the clause names evaluation explicitly.

</option>

## Export prints scripts with explicit intermediate assertions

`lh_export` prints a proof as the tactic script λHoare ran (preparation, one `refine` with ELPI's term and every intermediate assertion written out, each residual goal's tactic) and re-elaborates it under the template's header (D-M5-1).

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {note: "ELPI builds the derivation; export only prints it"}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M5 (`LambdaHoare/Export.lean`).

The term is already Lean source printed by ELPI, so the script has one `refine` for the whole body rather than one per proof node; each node is still a named LHL rule with its arguments explicit. λHoare's helpers the script needs (the `lh_destruct` normalization, the VCGen evaluation lemmas, the certificate's assertions) are copied into the region as its own declarations, none `partial` or `unsafe` (check C6).

<option id="pp-all-term" outcome="rejected">

Printing the elaborated term with `pp.all`: it round-trips, but is unreadable, huge on evaluation facts, and breaks on auxiliary `match` terms.

</option>

<option id="exact-compiled" outcome="rejected">

`exact` of a compiled λHoare constant: the region cannot import `LambdaHoare` (check C1).

</option>

<option id="elpi-in-region" outcome="rejected">

Running λHoare's tactic inside the region: it needs `import Elpi`, which the template's header forbids.

</option>

## The lh arm is graded in the Hoare arm

An `lh` attempt submits a certificate; its check runs `lh_hoare`, exports, and grades the region against the Hoare template, so the arm exercises unification of `HoareP`'s intermediate assertions (D-M5-2).

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {weight: primary}
- motivated_by:: [[glossary#Intermediate assertion]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M5 (`bench/run_lhl_tasks.py`, `bench/agent/check.py`).

Without an LLM, `lh` and `hoare` run the same tactic on the same certificate, so their solved sets coincide; `lh` adds the unification measure (`bench/results/M5-unif.json`).

<option id="grade-in-vcgen" outcome="rejected">

Grading `lh` in the VCGen arm: the agent would differ from Meta's VCGen agent only in who proves the conditions, and unification of `HoareP`'s assertions would not be exercised.

</option>

<option id="best-of-three" outcome="rejected">

The best of Hoare, WP and VCGen per task: cherry-picking inflates `lh`.

</option>

## Grading runs LHL's grader unchanged

Every verdict comes from LHL's own `lhl-elab`, `lhl-check` and comparator, built from the pinned clone and run on the spliced template; λHoare's own elaboration never counts (D-M5-3).

- motivated_by:: [[constraints#Results stay comparable with Meta's]] {weight: primary}
- motivated_by:: [[constraints#LHL is the only trusted semantics]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M5 (`bench/grader.py`, `bench/container.sh`).

Deviation from design D-M5-3: the no-LLM evaluation runs the grader's executables natively, without `lhlrun`'s `bwrap` sandbox, which is Linux-only; the regions graded are λHoare's own exports, not untrusted agent output. The LLM evaluation, which grades agent output, must run the grader in the container built from `runner/Containerfile` (`bench/container.sh`).

<option id="reimplement-sandbox" outcome="rejected">

Re-implementing the sandbox on macOS: it would no longer be Meta's grader.

</option>

<option id="claude-in-container" outcome="rejected">

Running Claude Code inside the container: the Pro login lives on the host.

</option>

## M5 scenarios amended to the built benchmark

Ten M5 tasks and scenarios were amended to the benchmark as built; no program spec changed, no proof obligation was weakened, and only LHL's grader decides what is solved.

- motivated_by:: [[decisions#Export prints scripts with explicit intermediate assertions]]
- motivated_by:: [[decisions#LHL's license limits P1 to the no-LLM evaluation]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M5 (`openspec/changes/archive/2026-12-20-m5-benchmarks/`). On the `site` line, adopted from the first M5 run (`6cf5848` on main) by the owner's decision of 2026-12-20.

The export prints the tactic script the driver ran (a `refine` per procedure body with every `R` written out, then the residual tactic), so no ELPI `lh.export.node` trace is needed; the Hoare steps are LHL's backward lemmas (`LHL.Hoare.seq_bw (R := …)`), not `HoareP.seq`. The round-trip runs in a fresh `lean` process. The failing-region and forbidden-constant scenarios are tested through the test-only option `lh.export.inject` (`break-refine`, `forbidden:<constant>`), since no built proof fails either way. In `M5-unif.json` only `seq_bw` needs an intermediate assertion (`ite_bw` and `while_bw` take none). The `lh` arm's no-LLM records copy the hoare arm's grade. Three `ok` benches (mergeSortBU, quickSortIter, quickSortRec) have no certificate yet and count as unsolved. The grader image is scripted (`bench/container.sh`) but not built, and the LLM pilot is not run: both serve only the gated LLM evaluation. `factorial`'s certificate leaves arithmetic on `fact` that the default closers miss, so its unification count comes from a probe (`bench/unif_probes.json`): the same certificate plus a residual `using` tactic. The probe is recorded with `"probe": true` and is never counted as solved. Export tests run with `Elab.async false`, and the recorded script is keyed per `lh_export` run, because Lean elaborates theorem bodies in parallel.


## Preemption-bounded interleaving search

The concurrent search switches threads only at steps on shared state and deepens the number of preemptions, 0 up to a bound (default 3), under a step fuel and a per-search budget (D-M6-1).

- motivated_by:: [[decisions#Refutation search with harvested constants]] {weight: primary}
- motivated_by:: [[glossary#Refutation]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M6 (`elpi/lh_conc_search.elpi`, `elpi/lh_conc_dom.elpi`).

Additions to the design, each a heuristic that can hide an execution but never invent one:
- A thread with no `assert` runs `segment` shared steps (default 1) for free. Running on past them costs one preemption and starts a new segment; switching away once they are spent is free, and the bound lifts when no other thread can step.
- Steps of a thread that holds an `assert` are tried first.
- Entry states are enumerated by Lean, one ELPI query each, and `pre` filters them before any search. Each search stops at the tactic's deadline (`gettimeofday`), so `timeout` bounds the whole run.
- The visited map keys a configuration on the runtime term and state with dead locals zeroed. Inside a procedure frame every local is kept. The key also holds the last thread and its segment count.
- Successors are enumerated structurally, not with `findall`, whose cost in lean-elpi grows with the bindings a query has made.

<option id="full-enumeration" outcome="rejected">

Full interleaving enumeration: exponential in GC's loops even with `M = 3`.

</option>

<option id="dpor" outcome="rejected">

Dynamic partial-order reduction: its pruning needs a dependency analysis we would have to trust for any claim of completeness.

</option>

## Concurrency witnesses replayed as Reach derivations

A found execution is emitted as an explicit `Reach` chain, one `CStep` constructor per step with `rfl` premises, closed by `not_cholds_of_fault_mkCEntry` or `not_cholds_of_post_mkCEntry` (D-M6-2).

- motivated_by:: [[constraints#LHL is the only trusted semantics]] {weight: primary}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M6 (`LambdaHoare/Conc/Refute.lean`, `LambdaHoare/Conc/Witness.lean`).

A step that runs an `atomic` or `await` body is emitted goal by goal through `reach_of_step`, a lemma proved from `Reach.step` and `Reach.fault` that leaves the step's result open. `parLeft` and `parRight` learn their state only from their goal, while their result is computed from the inner step; with `Reach.step` the result is fixed first and the body's `rfl` premises meet an unknown state. `lh_conc_refute from` replays a given execution (entry state, `havoc` values, schedule) through the same path.

The fault kind is passed explicitly: `evalExpr e σ = .error ?k` is not solved by unification. `pre` and `post` are decided with `decide +kernel` under a raised `maxRecDepth`, because the final state of a long run is a deep term. This is a kernel check and adds no axiom.

<option id="fuel-interpreter" outcome="rejected">

A fuel interpreter for `CStep` in Lean with a soundness proof, closed by `decide`: new proved code LHL lacks, and still one schedule to name.

</option>

## M6 split and scenarios amended

M6's rely-guarantee half moved unchanged to `m6b-conc-rg`, a quicksort mutant that is not buggy was replaced, and the GC mutants are refuted from given witnesses, their unaided search moved to `m6c-conc-search`.

- motivated_by:: [[decisions#Preemption-bounded interleaving search]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn (the split is the owner's decision, first taken on main on 2026-12-17 and adopted for the `site` line on 2026-12-20). M6 (`openspec/changes/archive/2026-12-20-m6-concurrency/`, `openspec/changes/archive/2026-12-20-m6b-conc-rg/`, `openspec/changes/archive/2026-12-20-m6c-conc-search/`).

The split moved RGCert, `lh_rg`, the `conc-rg` targets, D-M6-3, D-M6-4 and the requirements *Rely-guarantee certificate*, *Rely-guarantee proof terms* and *Concurrent benchmark proofs*. Meta's reference RG proofs are 1,118 lines (`parallelQuickSort`) and 2,727 (`gcCoarse`) over about 5,600 lines of lemmas, far more than the refutation half.

The drafted mutant had the right thread sort `[p, n - 1]`. It was not refuted (n ≤ 4, preemption bound 3, segment 0 and 2): the shared pivot cell is only ever rewritten with its own value. As task 1.4 provides, it was replaced by a right thread that sorts `[0, n - 1]`. That mutant is refuted with a lost element. No specification of an LHL program changed.

The GC scenarios were amended on 2026-12-17 by the owner's decision. The search, at about 19 ms per configuration on lean-elpi, does not reach either GC witness: `gcNoShade`'s needs an entry state of size 7 (92,868 candidates at that level), and from that very state 60,000 configurations at preemption bound 1 or 2 did not find it. Both mutants are refuted with `lh_conc_refute from` and a hand-built witness, checked by the kernel like a found one. The unaided scenarios moved unchanged to `m6c-conc-search`.

## RG certificates as a λHoare Lean structure

Rely-guarantee certificates are a λHoare Lean structure, `LambdaHoare.Conc.RGCert`: what `RG.ProgramProvable` quantifies over and per-node annotations in pre-order (D-M6-3).

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]] {weight: primary}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M6b (`LambdaHoare/Conc/Cert.lean`, `LambdaHoare/Conc/RG.lean`, `elpi/lh_conc_rg.elpi`).

The fields are the ghost type, contract table, rely, guarantee, precondition and entry ghost, then thread specs per `par`, loop invariants, branch preconditions, `seq` cuts, ghost moves, hint lemmas and `uses`: a lemma for a node's whole triple. A `seq`'s middle assertion is a cut, a loop's invariant, a used lemma's postcondition, or the weakest precondition of an assignment that follows, fixed by unification. The certificates of the two benchmarks take their lemma libraries from Meta's reference proofs. They are as long as the references, 873 against 859 lines and 2057 against 2043. `lh_rg` writes the top of the proof, and LHL's grader passes both.

<option id="rg-annots" outcome="rejected">

`LHL.Vcgen.Annots`: it has no rely, guarantee, ghost or thread specs.

</option>

<option id="rg-elpi-facts" outcome="rejected">

ELPI fact files: certificates would leave Lean, as rejected for sequential certificates.

</option>

## Atomic bodies proved by WP derivations

A compound atomic body gets `AtomicPost` through `AtomicPost.of_wp` from a `WpD` derivation built backwards by the region tactic `lh_rg_wpd` (D-M6-4, amended).

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]
- motivated_by:: [[constraints#Results stay comparable with Meta's]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. M6b (`LambdaHoare/Region/ConcRG.lean`). Amended from *Atomic bodies proved by the WP proof layer*. `lh_wp` proves only whole-program goals (`LHL.WP.ProgramProvable`). An atomic body is a loop-free `Cmd` under an empty contract table, so `lh_rg_wpd` applies the `WpD` constructors with `rfl` evaluations, and the exits go to the closer.

<option id="unfold-safe" outcome="rejected">

Unfolding `AtomicPost` to `LHL.Safe` and reasoning on `BigStep`: both are forbidden in `arms/conc-rg.json`.

</option>

## Locked proved with lock-holding cuts

The M6b scenario *Lock with a ghost* allows the two lock-holding cuts per thread that LHL's own `thread_rg` writes, instead of a certificate with no `seq` assertion.

- motivated_by:: [[decisions#RG certificates as a λHoare Lean structure]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn (the amendment is the owner's decision, taken on main on 2026-12-17 and confirmed for the `site` line on 2026-12-20). M6b (`tests/ConcRG.lean` `locked_ok`).

Without cuts, the middle assertion `lh_rg` infers before `UNLOCK m` is the weakest precondition of the release. It allows `holder = none`, and the other thread's `LOCK` can then take the lock, so the assertion is not stable under the thread's rely. The cuts state that the thread holds the lock, which is stable.

<option id="ghost-stabilise" outcome="rejected">

Strengthening each inferred assertion with the ghost facts the rely preserves: an open-ended inference that LHL's own proof does not need.

</option>

## Interleaving search scoped to a measured speedup

M6c records a profiled speedup of the interleaving search and its baseline. Unaided discovery of the two unsafe GC mutators is deferred, and both stay refuted from given witnesses.

- motivated_by:: [[decisions#Preemption-bounded interleaving search]]
- motivated_by:: [[decisions#Concurrency witnesses replayed as Reach derivations]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn (the scope is the owner's decision, taken on main on 2026-12-17 and confirmed for the `site` line on 2026-12-20). M6c (`elpi/lh_conc_search.elpi`, `bench/results/M6c.json`).

The visited key's liveness canonicalisation recomputed each `while tt` fixpoint per configuration: 70 ms of about 100 ms along the gcNoShade witness. It now computes each loop's live-in set once per search (21 ms). From the known gcNoShade entry state the search still expands about one configuration per 1.4 s and does not reach the witness in 900 s. That is three to four orders of magnitude short on lean-elpi.

<option id="random-phase" outcome="rejected">

A seeded random-schedule phase before the exhaustive one: each run still steps the interpreted mirror, and the witness needs a specific entry state, havoc values and preemption point.

</option>

<option id="native-engine" outcome="rejected">

A compiled search engine outside ELPI: deferred until lean-elpi offers a faster engine, since the design keeps the search in ELPI.

</option>

## Locals and loans are numbered

A place starts at the local's number, loan identifiers come from a counter in the state, and the LLBC signature has no HOAS binders: they are kept for R3's symbolic values (D-R1.1).

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]
- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R1 (`rust/elpi/lh_rs_sig.elpi`). Adopted for the `site` line from the first R1 run (`bf84584` on main) by the owner's decision of 2026-12-20.

LLBC declares every local up front and reuses it across `StorageLive` and `StorageDead`, so a binder gives no scoping, and lookup over variable keys would need a disequality LF cannot state. Identifiers (locals, loans, fields, variants) are unary numerals `z`, `s N`, which the exporter accepts as an ordinary syntax family.

<option id="hoas-locals" outcome="rejected">

HOAS binders for locals (`fn_body : (loc -> body) -> body`): no scoping gain, and lookup needs disequality.

</option>

## Machine integers are fixed-width bit strings

An integer of a type of width `w` is `v_int T B`, `B` its two's-complement bit pattern written as exactly `w` little-endian bits, and arithmetic is a set of LF rules over those bits (D-R1.2, amended).

- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn (the amendment is the owner's decision). R1 (`rust/elpi/lh_rs_sig.elpi`). Adopted for the `site` line from the first R1 run (`bf84584` on main) by the owner's decision of 2026-12-20.

The design bridged a family `nat` to Lean's `Nat` and computed with core `Nat` functions. lean-elpi 0.4.6 (pinned `707b200`) cannot export a bridged type inside a value constructor. Its export orders syntax families without counting bridged ones, so `v_int : ity -> nat -> val` fails. Patched locally, it then emits an unknown `Bt.Nat` and `sorry` for the arithmetic. Fixed-width bits stay in the exportable fragment. Overflow is a carry or a sign test, equality is structural, and the kernel checks each operation as a derivation of size proportional to the width (verified: `200 + 100` on 8-bit numerals, axiom-free).

<option id="bridged-nat" outcome="rejected">

`#bridge nat = Nat` with core `Nat` arithmetic: not exportable inside value constructors in lean-elpi 0.4.6.

</option>

<option id="lf-int" outcome="rejected">

An LF `int` with `pos`/`negsucc` constructors, or `#given` relations in a hand-written `Prim.lean`: the first needs arithmetic rules all the same, the second adds trusted Lean code.

</option>

## Stuck states are faults

Reading `v_bot`, an access whose loan cannot be ended, a projection that does not fit, `UndefinedBehavior`, an unknown function, and a `Break` or `Continue` deeper than the loops have explicit rules giving `o_fault f_stuck` (D-R1.3).

- motivated_by:: [[glossary#Panic freedom]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R1 (`rust/elpi/lh_rs_sig.elpi`). Adopted for the `site` line from the first R1 run (`bf84584` on main) by the owner's decision of 2026-12-20.

`Safe := ∀ o, Exec … o → …` would hold vacuously for any image a translator bug makes stuck if such states had no derivation, as `assume false` has none in LHL. A theorem about a wrong image must fail.

<option id="no-derivation" outcome="rejected">

Leaving stuck states without a derivation: makes `Safe` vacuous on them.

</option>

## Calls without a body read an external trace

The state carries a trace of events `ev F Args Ret Outs`. A call to an opaque function consumes the head event when it names that call; an empty or mismatched head gives `o_env`, which `Safe` admits (D-R1.4).

- motivated_by:: [[glossary#Assumed contract]]
- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R1 (`rust/elpi/lh_rs_sig.elpi`). Adopted for the `site` line from the first R1 run (`bf84584` on main) by the owner's decision of 2026-12-20.

`TraceOk` constrains only events of contracted functions, so a head naming another function must not be a fault, or every `FnHolds` with an opaque call would be false. Slice `len`, `Box::new` and `wrapping_{add,sub,mul}` are structural and get `builtin_*` rules instead of events.

<option id="empty-family" outcome="rejected">

No rule for opaque calls: every such call would have no derivation, and `Safe` would be vacuous.

</option>

## A hand-written statement file joins the trust base

`rust/LambdaHoareRust/Statement.lean`, at most 120 lines and reviewed, defines `Contract`, `ExtContract`, `EntryState`, `Safe`, `TraceOk` and `FnHolds` over the export (D-R1.5). Amended in R2: also the numeric views, at most 150 lines.

- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R1. Adopted for the `site` line from the first R1 run (`bf84584` on main) by the owner's decision of 2026-12-20.

`Safe` quantifies over all outcomes and is not an inductive judgment, so `lf_export` cannot produce it. LHL's trusted `Core.lean` holds `Safe`, `Holds` and `ProcHolds` beside `BigStep` for the same reason.

## LF premises are written in search order

Clauses of the LLBC signature write their `<-` premises in the order the search solves them, and carry no `#mode` until lean-elpi checks modes in that order.

- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R1. A lean-elpi defect, to be reported upstream. Adopted for the `site` line from the first R1 run (`bf84584` on main) by the owner's decision of 2026-12-20.

lean-elpi 0.4.6 stores `a <- b <- c` as the telescope `c → b → a`. Its mode checker reads that telescope front to back, so it checks `c` before `b`, while the search solves `b` before `c`. A clause that is mode-correct for the search is rejected (`call_body`), and the order the checker accepts makes the search loop on an unbound command.


## Charon JSON becomes ELPI terms by one generic mapping

`cargo lh` maps Charon's JSON to `j.*` ELPI terms (`j.obj`, `j.pr`, `j.arr`, `j.str`, `j.num`, `j.true`, `j.false`, `j.null`) knowing nothing of Charon's types; every constructor-specific choice is an ELPI clause (D-R2.1).

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R2 (`rust/crates/cargo-lh/src/jterm.rs`, `rust/elpi/lh_rs_translate.elpi`). Adopted for the `site` line from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20.

Numbers keep their written digits (`serde_json` with `arbitrary_precision`), so `u128` constants above 2^64 survive, and object keys keep file order (`preserve_order`). A Charon format change then touches only `.elpi` clauses, whose `% <Enum::Variant> — <file>:<line>` headers name what moved.

<option id="typed-model" outcome="rejected">

A typed Rust model of Charon's AST with serde: moves translation logic into Rust and breaks on every Charon change.

</option>

<option id="charon-ml" outcome="rejected">

Charon's OCaml library `charon-ml`: adds an OCaml toolchain.

</option>

## Unsupported constructs fail closed

Every Charon constructor outside R1 has a refusal clause; a refused function gets no image and a diagnostic naming the constructor and span, and a JSON form with no clause is `unknown Charon form <key>` (D-R2.2).

- motivated_by:: [[constraints#Rust semantics is the exported signature]]
- motivated_by:: [[decisions#Stuck states are faults]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R2 (`rust/elpi/lh_rs_translate.elpi`, `scripts/check-rs-translator.py`). Adopted for the `site` line from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20.

A refusal is a polymorphic poison term `lh.rs.bad Ctor Span` in the translated table. The host refuses the function when an entry reachable from it holds one, so a function that calls a refused function is refused too. Charon's `StatementKind::Borrowck` statements constrain only the borrow checker, so they become `s_nop` (`exec_nop` in the mirror), not a refusal.

<option id="catch-all-nop" outcome="rejected">

A catch-all clause mapping unknown statements to `Nop`: it would silently prove facts about a different program.

</option>

## Generics through Charon's monomorphisation

`cargo lh` runs Charon with `--monomorphize`, so generic functions arrive as instances; an item that is still generic is refused with `generic item not monomorphised: <name>` (D-R2.3).

- motivated_by:: [[constraints#Rust semantics is the exported signature]]
- motivated_by:: [[decisions#Rust scope is real crates]] {note: "amends it: generics and traits narrowed to monomorphic instances"}

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R2. Adopted for the `site` line from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20.

The semantics is untyped over values, so instances are what it can run. A generic function extracted as a root has no instance (the fixture `rust/tests/charon/r2_generic.llbc`). Calls with type arguments left and trait-method calls through a vtable are refused the same way.

<option id="type-binders" outcome="rejected">

Type binders in the signature: R1 has no type-level semantics, and trait resolution would move into the trusted base.

</option>

## Specs are read from source at Charon's spans

`cargo lh` would parse the source with `syn` at each function's Charon span to find `lh::*` attributes that a proc macro had erased before Charon ran (D-R2.4).

- motivated_by:: [[decisions#Prusti-style contracts with a Lean escape hatch]]

Status: superseded, 2026-12-18, by [[decisions#Contracts reach Charon as registered tool attributes]]. Spike S5 showed that Charon keeps registered tool attributes, so contracts are read from `item_meta.attr_info`, by path. A function whose span Charon marks as generated from a macro is refused.

## Contracts read numbers through views in the statement file

A crate function's contract is `Statement.lean`'s `Spec` over `Arg` views; it reads numbers through `Num.toNat`, `Bits.toNat`, `Bits.toInt`, `Val.len` and `Val.nth`, structural definitions in the statement file (D-R2.5, amended).

- motivated_by:: [[decisions#A hand-written statement file joins the trust base]]
- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn (the views and the 150-line cap are the owner's decision; the owner reviews the extension at R2's end). R2. Adopted for the `site` line from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20.

Specs then use ordinary `Int` arithmetic, which R3's provers handle well, and spec arithmetic is mathematical: Rust's `/` and `%` become `Int.tdiv` and `Int.tmod` (Lean's `/` on `Int` is Euclidean: -7 / 2 is -4 there and -3 in Rust). `rust/tests/Semantics.lean` checks the views on `i32` and `u32` boundaries.

<option id="lf-judgments" outcome="rejected">

Exported judgments `ValsLen`/`ValsNth` only, with bridge lemmas in R3: statements over relations are harder to read and to prove.

</option>

## ELPI runs in a compiled Lean executable

`cargo lh` runs the ELPI translator and the contract translator through `lh-rs`, a `lean_exe` of the `rust/` Lake package that loads the `.elpi` files with lean-elpi's host API and prints one JSON line per function.

- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R2 (`rust/LambdaHoareRust/Translate.lean`, `Main.lean`). Adopted for the `site` line from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20.

The Elpi library is precompiled, so the executable links in minutes once and translates the s5 crate in 0.23 s. The same executable runs R1's interpreter over conformance batches (`lh-rs batch`), which replaces `#eval` under `lake env lean` (interpreted; about 10 hours for R1's full run).

<option id="leanelpi-ffi" outcome="rejected">

A Rust binding to lean-elpi (the design's "leanelpi binding"): a second FFI surface to maintain for no gain over a subprocess.

</option>

## Contracts are decidable and checked against Rust evaluators

Each generated contract is a `match` on the arguments whose quantifier-free clauses are `Bool`s stated `= true`, so `decide` evaluates them; conformance compares each clause with a Rust evaluator that `cargo lh` emits from the same parsed spec.

- motivated_by:: [[decisions#Prusti-style contracts with a Lean escape hatch]]
- motivated_by:: [[constraints#Conformance runs with overflow checks]]

Status: accepted, 2026-12-20, owner Volodymyr Pavlyshyn. R2 (`rust/elpi/lh_rs_spec.elpi`, `rust/crates/cargo-lh/src/spec.rs`, `rust/tests/conformance/run.py`). Adopted for the `site` line from the first R2 run (`d07bd86` on main) by the owner's decision of 2026-12-20.

The design had the `lh-spec` macro emit the evaluator. `cargo lh` emits it instead (`spec_eval.rs`), because it holds the parsed spec and the parameter types from Charon. Each checked clause is also emitted alone as a `Spec` (`Check.lean`), so a disagreement names the clause. `rust/tests/Translate/Specs.lean` proves the `match` form equal to the existential form the scenarios state. Quantified and `_lean` clauses are listed for review in `specs.md`.

## Uniqueness by recursors and a mode analysis

Each judgment reachable from `exec` gets a uniqueness theorem `J.det`, with input and output positions from a groundness mode analysis of the signature, proved per mutual block by the recursors (`det_rec`) and an inversion tactic (`det_tac`).

- motivated_by:: [[decisions#LF premises are written in search order]]
- motivated_by:: [[decisions#Stuck states are faults]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn. R1b (`scripts/gen-exec-facts.py`, `rust/LambdaHoareRust/Det.lean`, `DetTac.lean`). Adopted for the `site` line from the first R1b run (`a90582f` on main) by the owner's decision of 2026-12-20.

The analysis starts from `exec`'s inputs and widens an input to an output only when the family stays well-moded and its clause heads do not overlap on the other inputs; `nsmem` is listed by hand. 224 judgments are moded and 203 have outputs. A handful of forward lemmas on numbers and bits (`DetFacts.lean`) close the cases where two clauses overlap on their heads but not on their premises.

<option id="structural" outcome="rejected">

Mutual structural recursion through `cases` with recursive calls: the kernel rejected the terms with an application type mismatch.

</option>

## exec? is a generated proof-carrying interpreter

`exec?` runs `ExecFn.lean`, generated from the signature: one function per moded judgment that tries its clauses in order and returns the outputs with the derivation, so `exec?_sound` is immediate.

- motivated_by:: [[decisions#Uniqueness by recursors and a mode analysis]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn. R1b (`rust/LambdaHoareRust/ExecFn.lean`, `ExecFacts.lean`). Adopted for the `site` line from the first R1b run (`a90582f` on main) by the owner's decision of 2026-12-20.

Fuel bounds the nesting of the `exec` block (statements, loop iterations, calls); since R1c the helpers share it, each premise with one unit less than its clause. They had a constant fuel of 100000, under which totality was false for a large enough state. The design had a hand-written `exec?` with a soundness proof by induction on fuel; generating it keeps it in step with the clauses.

## Totality is over well-formed inputs

The totality theorems of R1c assume well-formed programs and states: integers have their type's width, array bodies are lists, and no value is lent to nobody.

- motivated_by:: [[decisions#Stuck states are faults]]

Status: accepted, 2026-12-23, owner Volodymyr Pavlyshyn. R1c (`rust/LambdaHoareRust/Totality.lean`).

Without the condition the statement about `exec?` ([[decisions#exec? is a generated proof-carrying interpreter]]) is false: `strayLender_none` gives a state from which `exec?` has no outcome at any fuel. Fault clauses for ill-formed values would make it true, but would change the trusted signature for states no run should reach. Loop-free runs keep the state well formed; this is not proved for loops and calls.

## push2's specification is over Vec<u32>

`push2Spec` admits an argument whose view is a list of `u32` values, as the Rust type `&mut Vec<u32>` says; with any `Val` as element the theorem is false.

- motivated_by:: [[decisions#Stuck states are faults]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn. R1b (`rust/tests/Semantics.lean`). Adopted for the `site` line from the first R1b run (`a90582f` on main) by the owner's decision of 2026-12-20.

ELPI found the counterexample: with the vector `[v_mloan 0]` and a `TraceOk` trace the call ends in `co_fault f_stuck`. The owner chose to narrow the precondition rather than prove a weaker post; the counterexample is kept as a regression note next to the spec.


## Generated preconditions carry the argument types

A generated contract's `pre` begins with `ArgsTy args ts`, the parameters' Rust types read from Charon's signature and defined in `Statement.lean` (`Ty`, `ArgTy`, `Val.HasTy`), so a contract never admits an argument the type rules out.

- motivated_by:: [[decisions#push2's specification is over Vec<u32>]]
- motivated_by:: [[decisions#Contracts read numbers through views in the statement file]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn (the extension of the trust base and its cap of 220 lines are the owner's decision). R3 (`rust/LambdaHoareRust/Statement.lean`, `rust/elpi/lh_rs_spec.elpi`). From the first R3 run's work in progress (`1f2c5f2` on main).

Without the types a precondition such as `x < 100` for `incr(x: &mut u32)` admits a `v_int` of any width, or a value of another kind, on which the body faults: the theorem would be false, as `push2`'s was over arbitrary `Val`s. The statement file grows from 139 to 213 lines: the types, `Bits.len`, `Ity.width` (64 bits for `isize`/`usize`, the pinned target) and `Val.sumNat` for `sum_slice`'s contract.

<option id="untrusted-types" outcome="rejected">

The types in an untrusted file the contracts import: the meaning of a theorem's statement would then rest on code outside the trust base.

</option>

## A slice's type bounds its length

`Val.HasTy` gives a value of type `[T]` fewer than `2^63` elements, Rust's bound (a slice's length is at most `isize::MAX`), so every typed precondition carries it.

- motivated_by:: [[decisions#Generated preconditions carry the argument types]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn (a trust-base change to `rust/LambdaHoareRust/Statement.lean`). R3.

Without it `get`'s theorem is false under the semantics: `xs.len()` becomes a 64-bit `usize`, so a slice of `2^64` or more elements would wrap the length, fail the bounds check for an index the precondition admits, and panic. `sum_slice` and `max_index` need the bound for the same reason.

<option id="per-contract" outcome="rejected">

`#[requires(xs.len() < …)]` in each contract: it changes the specs, and every slice contract would have to repeat Rust's own invariant.

</option>

## The Rust WP is a Lean inductive proved sound

`Wp` and `WpCases` are hand-written Lean inductives over the exported LLBC semantics, proved sound by `Wp.sound`; they are not LF rules and not part of the trusted export (D-R3.1).

- motivated_by:: [[constraints#Rust semantics is the exported signature]]
- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]

Status: accepted, 2026-12-21. R3 (`rust/LambdaHoareRust/Proof/Wp.lean`, `Proof/WpSound.lean`). An opaque call is sound because its answers come from a trace under `TraceOk`, which holds of every suffix of the trace a run consumes.

<option id="wp-as-lf" outcome="rejected">

The WP as LF rules in the export: proof rules would join the trust base, and LF cannot state their premises over Lean propositions.

</option>

## Wp premises are the exported relations

The premises of a `Wp` rule are the exported judgments themselves, inverted symbolically by `rs_inv`; bit arithmetic is not inverted, its facts come from forward lemmas (D-R3.2, amended).

- motivated_by:: [[decisions#Uniqueness by recursors and a mode analysis]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn (the route of the first R3 run). R3 (`rust/LambdaHoareRust/Proof/Inv.lean`, `Proof/Arith.lean`, `Proof/Div.lean`). There is one definition of each judgment, the exported one. The original choice was evaluator functions proved equal to the relations.

## Rust certificates have the shape of LHL Annots

A Rust certificate is a `FnAnn` per function: loop invariants in pre-order and an optional contract, never an intermediate assertion; `RsAnnots` and `RsCandidates` collect them (D-R3.3).

- motivated_by:: [[decisions#Certificates are LHL Annots in Lean files]]

Status: accepted, 2026-12-21. R3 (`rust/LambdaHoareRust/Proof/Cert.lean`, `rust/certs/`). An invariant is a proposition over the arguments, the loop's entry state and the state at its head, written with untrusted view helpers. The tactic frames it: slots the body never writes keep their entry values.

<option id="rust-attribute" outcome="rejected">

Invariants as `#[lh::invariant]` attributes: it would mix certificates into the crate under test.

</option>

## Symbolic states have a concrete shape

A symbolic run keeps frames, loan ids and value constructors concrete, with integer bits and slice contents as free variables; ELPI plans the rules and Lean runs the plan (D-R3.4, amended).

- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: accepted, 2026-12-21, owner Volodymyr Pavlyshyn. R3 (`rust/elpi/lh_rs_proof.elpi`, `rust/LambdaHoareRust/Proof/Plan.lean`). Each `Wp.seq` assertion is found by Lean's higher-order pattern unification. Loops that carry reborrows, and a `&mut` reborrow of a vector with symbolic contents (`push2`), are outside what the tactic handles.

## Contracts are data over trace events

Assumed `std` contracts are data over trace events, each with a check, a check-iff lemma and a satisfiability lemma, so that no admitted call is left without an outcome.

- motivated_by:: [[glossary#Assumed contract]]
- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: accepted, 2026-12-23, owner Volodymyr Pavlyshyn. R4 (`openspec/changes/archive/2026-12-23-r4-std-contracts/`).

## std conformance by recorded events

Each contract is checked on events recorded from the real `std`, natively and under Miri. When an event fails, the real `std` wins and the contract is fixed.

- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]
- motivated_by:: [[decisions#Charon front end with an ELPI translator]]

Status: accepted, 2026-12-23, owner Volodymyr Pavlyshyn. R4 (`openspec/changes/archive/2026-12-23-r4-std-contracts/`).

## Case studies are adler2 and adler32

R4 verifies `adler2` 2.0.1 and `adler32` 1.2.0, chosen by the criteria written in R4's design before any work on them. `fnv`, the first candidate, fails two criteria.

- motivated_by:: [[decisions#Rust scope is real crates]]

Status: accepted, 2026-12-23, owner Volodymyr Pavlyshyn. R4 (`openspec/changes/archive/2026-12-23-r4-std-contracts/`). Chosen by the owner after the inspection below.

The criteria: published, `#![forbid(unsafe_code)]`, only `std` and `core`, at most about 2,000 lines, mostly integers, slices and structs, at least five `pub` functions. About 30 crates were screened on 2026-12-23.

- `adler32` 1.2.0: 354 lines, 8 `pub fn`. With integer constants all its functions translate.
- `adler2` 2.0.1: 442 lines, 6 `pub fn`. `compute`, and so `write_slice` and `adler32_slice`, is refused (`CastKind::Unsize`, a computed constant).
- `fnv` 1.0.7: no `forbid(unsafe_code)`, 1 `pub fn`. Rejected; a failing crate is replaced, not patched.

Both crates compute Adler-32, so the study says little about other kinds of code.

## Integer constants are translated to their literal

The translator replaces a read of a `const` whose initializer is one integer literal by that literal. Statics and computed constants stay refused.

- motivated_by:: [[decisions#Rust scope is real crates]]

Status: accepted, 2026-12-23, owner Volodymyr Pavlyshyn. R4 (`openspec/changes/archive/2026-12-23-r4-std-contracts/`). Added to R4 by the owner. The translator is untrusted and the signature is unchanged; conformance runs check the value.

## Contracts for functions on shared references wait

`std` functions that take or return `&` (`len`, `is_some`, slice iterators, range indexing) get no contract in R4. They wait for a separate, reviewed change of the trusted signature.

- motivated_by:: [[constraints#Rust semantics is the exported signature]]
- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]

Status: accepted, 2026-12-23, by the agent on the owner's delegation. R4 (`openspec/changes/archive/2026-12-23-r4-std-contracts/`). An opaque call sees a `&` argument as a loan, not the value behind it, so a contract could say nothing. The cost: `update_buffer`, the main loop of `adler32`, stays unverified.

## Event arguments show the value behind a shared borrow

An opaque call's event is matched against the value a top-level `&` argument points to, with loan markers removed. Every other argument is matched as it is.

- supersedes:: [[decisions#Contracts for functions on shared references wait]] {reason: "for arguments; functions that return a borrow still wait"}
- motivated_by:: [[decisions#Safe Rust with std as contract hypotheses]]
- motivated_by:: [[constraints#Rust semantics is the exported signature]]

Status: accepted, 2026-12-23, by the owner, who approved the edit of `rust/elpi/lh_rs_sig.elpi` before the proofs were repaired. R1d (`openspec/changes/archive/2026-12-23-r1d-shared-call-args/`). Safe Rust freezes the value behind a `&` during the call, so showing it once is enough. A `&` whose value cannot be read is a fault, not an unanswered call. Rejected: a new value `v_ref` (a clause in every judgment over values), giving contracts the state (changes `Statement.lean`), and more builtins (the assumption would leave `#lh_rs_assumptions`). A `&` inside a struct or an `Option` still shows as a loan.
