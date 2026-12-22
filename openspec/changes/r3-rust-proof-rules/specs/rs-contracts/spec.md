## MODIFIED Requirements

### Requirement: Spec translation to Spec
`rust/elpi/lh_rs_spec.elpi` SHALL translate a function's specs into `<f>.spec : LambdaHoare.Rust.Spec` in `rust/out/<crate>/Spec/<f>.lean`, naming parameters by the code's local mapping. Arguments SHALL be `Statement.lean`'s `Arg` values, with final values for `&mut`. Numbers SHALL be read through `Bits.toNat`, `Bits.toInt`, `Val.len` and `Val.nth`.

#### Scenario: Spec of get
- **WHEN** the specs of `get` are translated
- **THEN** `Spec/get.lean` defines `get.spec`, whose `pre` is a `match` on the arguments (so that `decide` evaluates it)
- **AND** `rust/tests/Translate/Specs.lean` proves `get.spec.pre args ↔ ∃ es i, args = [.shr (.v_array es), .val (.v_int .usize i)] ∧ es.AllTy (.int .u32) ∧ es.len < 2 ^ 63 ∧ i.len = 64 ∧ i.toNat < es.len`
- **AND** the file elaborates against the export

#### Scenario: old and the exit view of a mutable borrow
- **WHEN** `fn incr(x: &mut u32)` carries `#[lh_spec::requires(*x < 100)]` and `#[lh_spec::ensures(*x == old(*x) + 1)]`
- **THEN** `incr.spec.post` relates the final value `v_int .u32 b` to the entry value `v_int .u32 a` by `b.toNat = a.toNat + 1`

## ADDED Requirements

### Requirement: Preconditions carry the argument types
A generated `pre` SHALL begin with `ArgsTy args ts`, `ts` the parameters' types as Charon's signature gives them (`Statement.lean`'s `ArgTy`): an integer of its type's width, a slice of fewer than `2^63` values of the element type (Rust's `isize::MAX` bound), a struct or enum variant with fields of their types. A type the translator does not describe SHALL be `Ty.any`. A contract SHALL NOT admit an argument the Rust type rules out.

#### Scenario: Typed precondition of get
- **WHEN** the specs of `get(xs: &[u32], i: usize)` are translated
- **THEN** `get.spec.pre` requires `ArgsTy args [.shr (.slice (.int .u32)), .val (.int .usize)]`
- **AND** `rust/tests/Translate/Specs.lean` proves it equivalent to the arguments being a `u32` slice shorter than `2^63` and a 64-bit `usize` index in bounds
