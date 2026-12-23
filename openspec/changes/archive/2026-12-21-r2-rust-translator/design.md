## Context

R1 fixes the target: LF objects of `lh_rs_sig.elpi`, exported as `LambdaHoare.Rust.Llbc`, and `LambdaHoare.Rust.Contract` in `Statement.lean`. R2 fills the gap from a Cargo crate to those terms. It follows [[decisions#Charon front end with an ELPI translator]]: ELPI clauses, one per LLBC JSON form, each naming its Charon constructor. Contracts follow [[decisions#Prusti-style contracts with a Lean escape hatch]].

Charon facts used here come from `main` @ `a6031c2` (2026-12-15). **Spike S5 must confirm each of them against the pinned version.**

- The output file has the top-level fields `charon_version` and `translated`. `translated` holds `type_decls`, `fun_decls`, `global_decls`, `trait_decls` and `trait_impls`.
- `FunDecl.body` is `Body::Structured(ExprBody)`, with `locals: Locals { arg_count, locals: [Local { index, name, ty }] }` and `body: Block { span, id, statements }`.
- `Statement` is `{ span, id, kind: StatementKind, comments_before }`.
- Enums serialise in serde's externally tagged form: `{"Assign": [place, rvalue]}`, `"Return"`.
- `Place` is `{ kind: PlaceKind, ty }`, with `PlaceKind::Projection(Box<(Place, ProjectionElem)>)` serialised as a two-element array.
- `Rvalue::Use(Operand, WithRetag)` and `Operand::Copy(Place, TraitRef)` carry new second fields that older Charon lacked.
- Type and constant nodes are hash-consed and deduplicated unless `--no-dedup-serialized-ast` is passed.
- Attributes are in `item_meta.attr_info.attributes`, as `Attribute::Unknown(RawAttribute { path, args })`. Charon also has `Attribute::IsContract` and `HasContract`, whose meaning S5 should note.
- Options exist for `--monomorphize`, `--precise-drops`, `--reconstruct-asserts`, `--reconstruct-panic-calls`, `--treat-box-as-builtin`, `--start-from` and `--extract-opaque-bodies`.

## Goals / Non-Goals

**Goals:**

- A translator whose every clause names one Charon constructor, plus a coverage check.
- Refusal rather than a guess for anything outside R1.
- A generated Lean file per crate that elaborates against the export.
- Contracts that read like Prusti and translate with the code's own name mapping.
- A `cargo lh` that runs on stable Rust and reports structured, machine-readable errors.

**Non-Goals:**

- Proving the translator correct: it is untrusted and tested.
- Supporting several Charon versions at once.
- Loop invariants in Rust attributes: certificates stay in Lean ([[decisions#Certificates are LHL Annots in Lean files]] has the Track B analogue).

## Decisions

### D-R2.1 Charon JSON becomes ELPI terms by one generic mapping (new)

**Choice:** `cargo lh` maps `serde_json::Value` to ELPI terms with no knowledge of Charon:

| JSON | ELPI term |
|---|---|
| object | `j.obj [j.pr "k" V, …]`, keys in file order |
| array | `j.arr […]` |
| string | `j.str "s"` |
| integer | `j.num N` (unbounded; `u128` safe) |
| `true` / `false` / `null` | `j.true` / `j.false` / `j.null` |

Every constructor-specific decision lives in ELPI clauses.

**Rejected:**

- A typed Rust model of Charon's AST with serde. It moves translation logic into Rust, which [[decisions#Charon front end with an ELPI translator]] rejected (`rust-translator`), and it breaks on every Charon change.
- Charon's OCaml library `charon-ml`: it adds an OCaml toolchain.

**Reasons:** a Charon format change then touches only `.elpi` clauses, whose `%` headers name what moved. Edge: `motivated_by:: [[decisions#Charon front end with an ELPI translator]]`.

### D-R2.2 Unsupported constructs fail closed (new)

**Choice:** for every Charon constructor that R1 does not cover, `lh_rs_translate.elpi` has a refusal clause, for example `% StatementKind::InlineAsm — refused (R1 out of scope)`. The refusal raises `unsupported(Ctor, Span)`. A JSON form with no clause at all raises `unknown Charon form` naming the key. `scripts/check-rs-translator.py` checks that each constructor of the pinned Charon is either translated or refused.

**Rejected:** a catch-all clause that maps unknown statements to `Nop`. That would silently prove facts about a different program.

**Reasons:** [[glossary#Rust image]] faithfulness is settled outside the kernel, so the translator must never guess. Edge: `motivated_by:: [[constraints#Rust semantics is the exported signature]]`.

### D-R2.3 Generics through Charon's monomorphisation (new)

**Choice:** `cargo lh` runs Charon with `--monomorphize`. Generic functions and trait methods then arrive as instances, and trait calls as direct `FnOperand::Regular` calls. An item that is still generic is refused with `generic item not monomorphised`.

**Rejected:**

- Type binders in the signature (`pi t:ty\`). This is more general, but R1 has no type-level semantics, and trait resolution would move into the trusted base.
- Erasing generics without monomorphising. Then `TraitRef`-resolved calls lose their target.

**Reasons:** the semantics is untyped over values, so instances are exactly what it can run. This narrows "generics and traits" in [[decisions#Rust scope is real crates]] to monomorphic instances. That is an **amendment** to record.

### D-R2.4 Specs are read from source at Charon's spans (superseded)

**Superseded** (2026-12-18, owner's alignment of R2 with S5): S5 showed that Charon keeps registered tool attributes, so contracts are read from Charon's `item_meta.attr_info.attributes`, matched by path ([[decisions#Contracts reach Charon as registered tool attributes]], and the spike outcomes below). The text that follows is kept for the record.

**Choice:** users write `use lh_spec as lh;` and then `#[lh::requires(e)]`. The proc macro returns the item unchanged, so the attribute is gone after macro expansion, before MIR, and Charon cannot see it. `cargo lh` takes each function's `item_meta.span` from the JSON, parses that file with `syn`, finds the `fn` item at the span, and reads its `lh::*` attributes. If S5 shows Charon keeps an attribute in some form (`Attribute::Unknown`, or `IsContract`/`HasContract`), that form is used and the source read becomes the fallback.

**Rejected:**

- `#![register_tool(lh)]`: unstable, so annotated crates would no longer build on stable `rustc`.
- Spec functions compiled by `rustc` and translated by Charon (the Creusot/Prusti route). This is typed and robust, but `forall` and `old` are not executable, and it needs compiled stubs. Kept as **deferred**, pending what Charon's `IsContract` provides.

**Reasons:** S5's question "do `#[lh::…]` attributes survive?" has a predictable answer for proc-macro attributes. The design must not depend on it.

### D-R2.5 Spec vocabulary is LF judgments in the signature (amended)

**Amended** (2026-12-18, owner's decision): contracts read numbers through small structural definitions in `Statement.lean`. These are `Num.toNat`, `Bits.toNat`, `Bits.toInt` (two's complement), `Val.len` and `Val.nth`, and the file's cap rises to 150 lines. Specs then use ordinary `Nat`/`Int` arithmetic, which R3's provers handle well. A crate function's spec is `Statement.lean`'s `Spec` over `Arg`s; `Contract` stays the form for functions without a body (R4). The text that follows is kept for the record.

**Choice:** contracts mention only exported constructors and two exported judgments, `Llbc.ValsLen` and `Llbc.ValsNth`, for `len()` and indexing. Arguments are seen through views: the value behind a reference at entry, and for `&mut` also at exit, as R1's `Contract` defines.

**Rejected:** a hand-written `SpecLang.lean` of accessor functions. It would be another trusted file shaping what statements mean.

**Reasons:** the statement stays within [[constraints#Rust semantics is the exported signature]]. R3 proves the bridge lemmas (`ValsLen es n ↔ …`), untrusted.

### Pipeline

```mermaid
sequenceDiagram
  participant U as user crate
  participant C as cargo lh (stable)
  participant CH as charon (pinned nightly, subprocess)
  participant E as leanelpi binding + lh_rs_translate.elpi
  participant L as lake env lean
  U->>C: cargo lh translate --fn get
  C->>CH: charon … --monomorphize --no-dedup-serialized-ast --start-from crate::get
  CH-->>C: crate.llbc (JSON)
  C->>C: check charon_version; JSON → j.* terms; syn reads lh::* attrs at spans
  C->>E: lh.rs.tr.crate J Names Image, lh.rs.spec.fn Spec Names Contract
  E-->>C: LF objects or unsupported(Ctor, Span)
  C->>C: print Lean via generated printer (scripts/gen-rs-printer.py)
  C->>L: rust/out/<crate>/{Image,Spec}.lean
  L-->>C: elaborated, or type error (translator bug)
  C-->>U: report (text or --message-format json)
```

### Representative clause and the Lean it emits

```
% StatementKind::Assign — charon/src/ast/bodies/structured.rs:54 (a6031c2; S5 confirms)
% deterministic: the JSON key decides the clause, so the cut prunes nothing a later clause could use
pred lh.rs.tr.stmt i:json, o:stmt.
lh.rs.tr.stmt (j.obj [j.pr "Assign" (j.arr [JP, JR])]) (s_assign P R) :- !,
  lh.rs.tr.place JP P, lh.rs.tr.rvalue JR R.

% Operand::Move — charon/src/ast/bodies/expressions.rs (enum Operand)
lh.rs.tr.operand (j.obj [j.pr "Move" JP]) (op_move P) :- !, lh.rs.tr.place JP P.

% PlaceKind::Local — charon/src/ast/bodies/places.rs (enum PlaceKind)
lh.rs.tr.place (j.obj Fs) (p_local N) :- j.field "kind" Fs (j.obj [j.pr "Local" (j.num N)]), !.
```

For the MIR line `_2 = move _1` (Charon JSON `{"Assign":[{"kind":{"Local":2},…},{"Use":[{"Move":{"kind":{"Local":1},…}},"No"]}]}`), the generated printer writes:

```lean
LambdaHoare.Rust.Llbc.Stmt.s_assign (LambdaHoare.Rust.Llbc.Place.p_local 2)
  (LambdaHoare.Rust.Llbc.Rvalue.rv_use (LambdaHoare.Rust.Llbc.Operand.op_move
    (LambdaHoare.Rust.Llbc.Place.p_local 1)))
```

This mirrors how LHL's `Cmd.lassign` is the target of `BigStep.lassign_ok` (`LHL/Core.lean:433`). R1's `exec_assign` gives this term its meaning.

### Spec translation example

The function:

```rust
#[lh::requires(i < xs.len())]
#[lh::ensures(result == xs[i])]
fn get(xs: &[u32], i: usize) -> u32 { xs[i] }
```

Charon's `locals` name `xs` as local 1 and `i` as local 2, so the views are positions 0 and 1. `lh_rs_spec.elpi` emits:

```lean
def get.spec : LambdaHoare.Rust.Contract where
  pre  := fun vs => ∃ es n i, vs = [.v_array es, .v_int .usize i] ∧ Llbc.ValsLen es n ∧ i < n
  post := fun vs r _ => ∀ es i, vs = [.v_array es, .v_int .usize i] → Llbc.ValsNth es i r
```

Signed types read as `Int.bmod ↑x (2^w)`. `old(e)` reads the entry view, and `*x` in `ensures` reads the exit view of `&mut x`.

### Sides

- **Rust (`cargo lh`):** subprocesses, generic JSON mapping, `syn` parsing, file output, and the error report.
- **ELPI:** every translation decision, for code and for specs.
- **Lean:** elaborating `Image.lean` and `Spec.lean` against the export. The kernel sees only these definitions when later theorems use them.

### Agent-facing design

- **An LLM writes:** `#[lh::requires]`/`#[lh::ensures]` contracts on crate functions, and `requires_lean`/`ensures_lean` when the spec language is too weak.
- **Mechanical:** extraction, translation, printing and elaboration.
- **Errors:** each error is one JSON object, for example `{"stage":"translate","fn":"crate::get","span":"src/lib.rs:7:5","charon_ctor":"StatementKind::InlineAsm","rule":"lh.rs.tr.stmt","message":"unsupported in R1","doc":"rust/docs/translator.md#unsupported"}`. Spec errors name the attribute, the token span and the unknown identifier.
- **File size:** generated files are split per function (`Image/<fn>.lean`) so that each checks alone in seconds.

## Risks / Trade-offs

- **Charon format churn.** Mitigation: pin; `cargo lh` refuses any other `charon_version`; clause headers name constructors; `check-rs-translator.py` diffs against the pinned AST.
- **The `syn` source read finds the wrong item** (macros generating functions). Mitigation: match by span and name, and refuse functions generated by macros, with an error.
- **Monomorphisation blow-up.** Mitigation: `--start-from` only the functions under verification; record instance counts.
- **Spec language too weak.** Mitigation: the `requires_lean`/`ensures_lean` escape hatch.
- **The printer drifts from the export.** Mitigation: the printer is generated from `lh_rs_sig.elpi` by `scripts/gen-rs-printer.py`, and Lean elaboration catches the rest.
- **`leanelpi` Rust binding performance** on large crates. Mitigation: per-function queries, with times recorded.

**Measurements** go to `bench/results/R2.json`:

- Charon time per crate;
- translation time per function;
- image size (Lean characters, constructor count);
- elaboration time;
- refusals by constructor;
- monomorphised instance count.

## Spike outcomes (M0)

S5 changed the contract route ([[decisions#Contracts reach Charon as registered tool attributes]]); this supersedes the `syn` source read above, which becomes unnecessary:

- Users write `#[lh_spec::requires(e)]` / `#[lh_spec::ensures(e)]`. The macro re-emits `#[cfg_attr(lh_verify, lh::requires(e))]`, the crate root carries `#![cfg_attr(lh_verify, feature(register_tool))]` and `#![cfg_attr(lh_verify, register_tool(lh))]`, and `cargo lh` runs `charon cargo --rustc-arg=--cfg=lh_verify`. A stable build never sees the tool attributes, which answers the rejection of `register_tool` above.
- Do not alias the crate as `lh` (`use lh_spec as lh`): the re-emitted `lh::requires` would then be ambiguous between the tool and the alias.
- Charon keeps the attributes as `Unknown { path, args }`; the macro route reverses their order and empties `source_text`, so contracts are matched by path, never by position or source text.
- The LLBC JSON is hash-consed: `{"Deduplicated": n}` refers to an earlier `{"Value": [n, …]}`. The translator resolves these before mapping to `j.*` terms.
- `x += 1` on `i32` is a call to `add_with_overflow` followed by an `Assert` statement with `check_kind: Overflow(Add)` and failure `panic(panic_const_add_overflow)`; panics are explicit statements, not a separate check constructor.
- Charon is pinned in `rust/charon-version` (0.1.343, nightly-2026-11-25). `rust/tests/charon/s5.llbc` is the first committed LLBC.
