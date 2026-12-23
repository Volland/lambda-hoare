# The Rust translator (R2)

`cargo lh` turns a Cargo crate into its *image*: Lean definitions of the crate's functions as LLBC
terms of R1's semantics (`docs/semantics.md`). Nothing on this path is trusted. Each image is
checked twice. Lean elaborates it against the export, and conformance runs it against rustc and
Miri (`rust/tests/conformance/run.py`). A theorem about an image is about the program *under our
semantics and this translation*, and conformance can only fail to refute them.

## The path

1. **Extract.** `cargo lh extract` runs the pinned Charon (`rust/charon-version`: 0.1.343 at
   a6031c2, nightly-2026-11-25) as a subprocess. It passes `--monomorphize --hide-marker-traits
   --no-dedup-serialized-ast --rustc-arg=--cfg=lh_verify` and one `--start-from crate::f` per
   `--fn`, and writes `target/lh/<crate>.llbc`. Output from another Charon version is refused with
   `charon version mismatch: file <v>, pinned <pin>` and exit code 2.
2. **Map.** `cargo lh` maps the JSON to ELPI terms (`j.obj`, `j.pr`, `j.arr`, `j.str`, `j.num`,
   `j.true`, `j.false`, `j.null`) knowing nothing of Charon's types. Numbers are kept as written,
   so `u128` values above 2^64 survive, and object keys keep file order.
3. **Translate.** The compiled `lh-rs translate` (`rust/LambdaHoareRust/Translate.lean`) loads
   `rust/elpi/lh_rs_syntax.elpi` and `rust/elpi/lh_rs_translate.elpi` and asks ELPI for each
   function's table. `lh_rs_syntax.elpi` is generated from the signature by
   `scripts/gen-rs-printer.py`. The translator has one clause per Charon constructor, headed
   `% <Enum::Variant> — <file>:<line>` at the pin. The host keeps the table entries reachable from
   the root and prints them in the signature's syntax and as Lean.
4. **Write.** For each function `f`, `rust/out/<crate>/Image/<f>.lean` defines `f.table`, `f.id`
   and `f.image` (for `#lh_rs_run`). `Names.lean` maps Rust paths to ids. `images.json` is what
   conformance reads. Every file is elaborated with `lake env lean`, and a failure is reported as a
   translator bug. Output is deterministic.

```
cargo lh extract   --fn incr --fn get          # in the crate
cargo lh translate --fn incr                   # extract, translate, write rust/out/<crate>/
cargo lh check     --llbc target/lh/x.llbc     # translate and report, write nothing
cargo lh translate --message-format json       # one JSON diagnostic per line on stdout
```

The exit code is 0 when everything translated, 1 when there are diagnostics about the crate, and 2
when the command could not run (no Charon, wrong version, bad arguments). `LH_CHARON` names the
pinned Charon binary. `LH_HOME` (or `--lh-home`) names this repository. `LH_RS_ELPI` and
`LH_OUT_DIR` replace `rust/elpi` and `rust/out`; the mutation tests use them.

A diagnostic is `{"stage", "fn", "span", "charon_ctor" | "rule", "message", "doc"}`. `stage` is
`translate` or `spec`, and `span` is `file:line:col` in the crate.

## Coverage

`scripts/check-rs-translator.py` checks that every constructor of the enums the semantics reads
(`rust/elpi/charon-ctors.json`) has a header in the translator, translated or refused, at the
line the pin gives. `--self-test` removes the `SwitchScrutinee::Discriminant` clauses and expects
the check to name them. The script also checks that generated files declare only `def`s.

Charon's `StatementKind::Borrowck` statements (`FakeRead` and the like) are translated to `s_nop`:
they constrain the borrow checker and do nothing at run time.

## Unsupported

<a id="unsupported"></a>A construct outside R1 stops the translation of its function. The function
gets no image, and the diagnostic names the Charon constructor (`charon_ctor`), the function and
its span. Examples: `StatementKind::InlineAsm`, raw pointers (`AggregateKind::RawPtr`,
`BorrowKind::RawPtr`), globals other than integer constants (`PlaceKind::Global`), trait-method calls through a vtable, and
float constants. A JSON form with no clause at all is `unknown Charon form <key>`. No clause maps
an unknown form to another statement. A function that reaches a refused function is refused too.

## Generic items

<a id="generic"></a>R2 translates monomorphic instances only. `--monomorphize` makes Charon emit
one instance per use. A function that is still generic (one extracted as a root without an
instance, or a call with type arguments left) is refused with
`generic item not monomorphised: <name>`. Extract the instance you want by calling it from a
monomorphic function, and verify that one.

## Specs

<a id="specs"></a>Contracts (`#[lh_spec::requires(..)]` and its relatives) are read from Charon's
output and translated by `rust/elpi/lh_rs_spec.elpi`. See `docs/contracts.md`.
