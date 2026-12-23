## Context

The contract machinery that R4 builds on comes from R1, R2 and R3:

- **R1:** a call to a function with no body consumes the head event `ev F Args Ret Outs` of the state's trace. `Statement.lean` defines `ExtContract` (`pre` on argument views; `post` on argument views, result or panic, and exit views of `&mut` arguments), `TraceOk ext tr` (each event of `tr` whose function has a contract in `ext` satisfies `pre → post`), and `FnHolds ext prog f spec`.
- **R2:** produces `Names.lean`, which maps Charon item paths to ids.
- **R3:** gives `Wp.opaque`. To use a call, the prover shows `pre` on the arguments and continues for every `(r, outs)` that `post` allows, like `LHL.WP.WpD.call` (`LHL/WP/WP.lean:151`) with the contract table `Γ`. LHL's CLIB benchmark states callees the same way: as `ProcHolds` hypotheses (`LHL/Core.lean:632`).

R4 fills `ext` with reviewed contracts. It then evaluates the whole Track B pipeline on real crates.

## Goals / Non-Goals

**Goals:**

- Every `std` function a case study calls has exactly one contract.
- Each contract is tested against the real `std` (native and Miri), shown satisfiable, and listed in every report.
- Two or three real safe crates are verified end to end, with honest scope reporting.

**Non-Goals:**

- Proving `std` correct.
- Modelling capacity, allocation failure or `unsafe` internals.
- A general specification language for `std`, beyond what the case studies use.

## Decisions

### D-R4.1 Assumed contracts are Lean data over trace events, each with a satisfiability theorem (new)

**Choice:** each contract is a `def` of type `LambdaHoare.Rust.ExtContract` in `Std/<Module>.lean`, with:

- a docstring: Rust path, toolchain version, conformance file;
- a Boolean twin `check : Event → Bool` and its lemma `check_iff`, so that recorded events can be checked by `decide`;
- a theorem `<c>_sat : ∀ a, c.pre a → ∃ r o, c.post a r o`, so that no admitted call is left with no allowed outcome.

Model helpers such as `Vals.toList : Llbc.Vals → List Llbc.Val` live in `Std/Model.lean`, structural and reviewed with the contracts.

**Rejected:**

- `axiom`s for `std` behaviour, which the axiom rules forbid.
- `#given` families bound to fixed definitions, which fix a meaning instead of assuming one (R1 D-R1.4).
- Contracts in Rust attributes on `std` items: we cannot annotate `std`.

**Reasons:** the vacuity risk named in [[decisions#Safe Rust with std as contract hypotheses]] gets a checked mitigation. Edge: `motivated_by:: [[glossary#Assumed contract]]`.

### D-R4.2 Conformance by recorded events, with the real std winning (new)

**Choice:** for each contract, `rust/tests/std-conformance/` holds a test that calls the `std` function on at least 200 seeded inputs, natively and under `cargo miri test`. It writes the events (argument views, result or panic, exit views) to `events/<c>.json` with sorted keys. `#lh_rs_check_events` evaluates `check` on each event. When an event fails a contract, the real `std` wins: the contract is fixed (with review), its `_sat` theorem is redone, every theorem whose `ext` includes it is rebuilt, and the event is kept as a regression.

**Rejected:**

- Reviewing contracts against `std` documentation only: documentation omits panics and edge cases (`Vec::remove` on an out-of-range index).
- Charon-extracted `std` bodies run in our interpreter: these depend on intrinsics and `unsafe` that R1 does not cover.

**Reasons:** the same discipline as R1's conformance. Edge: `motivated_by:: [[decisions#Charon front end with an ELPI translator]]` (conformance backs every unverified link).

### D-R4.3 Case studies are chosen by criteria, not by name, before work starts (new)

**Choice:** a candidate crate qualifies only if all of the following hold:

- it is published on crates.io;
- it declares `#![forbid(unsafe_code)]`;
- it depends only on `std` and `core`;
- it has at most about 2,000 lines;
- its code is mostly integers, slices, `Vec`, `Option`/`Result`, structs and enums;
- it has at least five `pub` functions with properties worth stating.

Candidates to evaluate first: the hashing crate `fnv` (for `FnvHasher::write`, a byte loop with `wrapping_mul`) and a checksum crate such as `adler2`. A third is picked by the same criteria. The chosen versions and the reasons are recorded in `tg.md` before verification starts. A crate that fails the criteria on inspection, for example by turning out to use `unsafe`, is replaced, not patched.

**Reasons:** this avoids choosing crates for being easy to prove after the fact. Edge: `motivated_by:: [[decisions#Rust scope is real crates]]`.

### Deferred: verify safe `std` bodies instead of assuming them

Charon can extract `std` bodies (`--extract-opaque-bodies`). Safe ones (`Option::unwrap`, `Option::is_some`, `cmp::max`) could then be proved with R3 and their contracts dropped from `ext`. This is deferred: the bodies route through intrinsics and `#[rustc_*]` attributes that R1 refuses. It is reconsidered after the first case study reports which contracts it needed.

### Flow

```mermaid
flowchart LR
  STD["real std (pinned stable)"] -->|seeded calls, native + Miri| EV["events/<c>.json"]
  EV -->|"#lh_rs_check_events (decide via check_iff)"| C["Std/<M>.lean : ExtContract<br/>+ check + check_iff + _sat"]
  C -->|reviewed| EXT["ext table per crate"]
  MAP["lh_rs_std.elpi<br/>Charon path → contract"] --> EXT
  CRATE["case-study crate<br/>#![forbid(unsafe_code)]"] -->|cargo lh (R2)| IMG["images + specs"]
  IMG --> WP["lh_rs_wp (R3)<br/>Wp.opaque uses EXT"]
  EXT --> WP
  WP --> THM["theorem : FnHolds ext prog f spec"]
  THM --> REP["#lh_rs_assumptions → REPORT.md"]
```

### Representative contract, clause and emitted term

The contract for `Vec::push`:

```lean
/-- `alloc::vec::Vec::<T>::push` (checked on rustc <pinned stable>;
    conformance: rust/tests/std-conformance/src/vec_push.rs). Allocation failure is not modelled. -/
def LambdaHoare.Rust.Std.Vec.push : LambdaHoare.Rust.ExtContract where
  pre  := fun a => ∃ es x, a = [.v_array es, x]
  post := fun a r o => ∀ es x, a = [.v_array es, x] →
            r = .r_val (.v_adt 0 .vnil) ∧ ∃ es', o = [.v_array es'] ∧ es'.toList = es.toList ++ [x]

theorem LambdaHoare.Rust.Std.Vec.push_sat : ∀ a, Vec.push.pre a → ∃ r o, Vec.push.post a r o
```

The path mapping (the printed form of Charon's `Name` is confirmed in S5):

```
% Std.Vec.push — alloc::vec::Vec<T>::push; Charon item_meta.name as printed by the pinned version
pred lh.rs.std.contract i:string, o:term.
lh.rs.std.contract "alloc::vec::{alloc::vec::Vec<@T>}::push" {{ LambdaHoare.Rust.Std.Vec.push }}.
```

R3's clause for an opaque call then emits a `Wp.opaque` node. That node mirrors `WpD.call` (`LHL/WP/WP.lean:151`), with the contract found in `ext` by `rfl` and `pre` closed by unification with the argument views:

```lean
LambdaHoare.Rust.Proof.Wp.opaque (c := LambdaHoare.Rust.Std.Vec.push)
  (rfl : ext.lookup 17 = some LambdaHoare.Rust.Std.Vec.push)
  ⟨es, x, rfl⟩                                   -- pre on the argument views
  (fun r o hpost => …)                           -- continue for every allowed result
```

### Sides

- **ELPI:** maps paths to contracts and builds `Wp.opaque` terms (R3 machinery).
- **Lean:** elaborates contracts, decides `check` on events, and proves `_sat`.
- **The kernel:** checks case-study theorems. Their statements show `ext`, which `#lh_rs_assumptions` prints.

### Agent-facing design

- **An LLM may draft:** new contracts (with `check`, `check_iff` and `_sat`), and contracts and certificates for case-study functions. A human reviews every contract before it enters `Std/`, since contracts shape meaning.
- **Mechanical:** event recording, event checking, path mapping and the reports.
- **Errors:**
  - a missing contract: `no assumed contract for core::option::Option::<T>::expect (called in fnv::…::write at src/lib.rs:88); add one to rust/LambdaHoareRust/Std/ — see rust/docs/std.md#adding`;
  - a failed event: `std conformance: Std.Vec.pop fails on event #37 {args: [[]], ret: None, outs: [[]]}: post requires ret = Some _ — the real std wins; fix the contract`.

## Risks / Trade-offs

- **A wrong contract makes theorems misleading.** Mitigation: review, event conformance (native and Miri), `_sat` theorems, and listing in every report.
- **Contracts too weak for proofs.** Mitigation: strengthen them, then rerun conformance. Never weaken a crate's spec to fit.
- **`std` version drift.** Mitigation: pin the stable toolchain; contracts name it; CI reruns conformance on a toolchain bump.
- **Charon path naming changes.** Mitigation: S5 pin; a mapping clause per path; a missing mapping is an error.
- **Case studies need features outside R1–R3** (trait objects, `Drop` impls, iterator adaptors). Mitigation: report the function as not done with the reason. Scope is measured, not hidden.

**Measurements** go to `bench/results/R4.json`:

- number of contracts and events checked per contract;
- per crate: `pub` functions, functions proved, functions refused by reason, assumed contracts used, certificate lines against code lines, and proof time.
