# Contracts (R2)

Functions carry Prusti-style contracts from the `lh-spec` crate:

```rust
#![cfg_attr(lh_verify, feature(register_tool))]
#![cfg_attr(lh_verify, register_tool(lh))]
use lh_spec::{ensures, requires};

#[requires(i < xs.len())]
#[ensures(result == xs[i])]
pub fn get(xs: &[u32], i: usize) -> u32 { xs[i] }
```

Each attribute expands to the unchanged item plus `#[cfg_attr(lh_verify, lh::requires(..))]`, so a
normal (stable) build ignores it. Charon builds with `--cfg lh_verify`, keeps the tool attribute
in `item_meta.attr_info` as `Unknown { path: "lh::requires", args }`, and `cargo lh` reads it from
there, by path. A function that a macro generated is refused.

`cargo lh translate` writes:

- `rust/out/<crate>/Spec/<f>.lean`: `f.spec : LambdaHoare.Rust.Spec`, the contract with its source
  text in the doc comment;
- `specs.md`: every contract beside the Lean it became, with clauses marked **review** when spec
  conformance cannot check them;
- `Check.lean`, `spec_eval.rs` and `specs.json`: each checked clause alone, in Lean and as a Rust
  evaluator, for conformance.

The generated contract is untrusted, but it is part of what a theorem about `f` states. Read
`specs.md`.

## The language

Spec expressions are Rust expressions over the parameters:

| Form | Meaning |
|---|---|
| `x`, `*x` | a parameter's value at entry; in `ensures`, `*x` of a `&mut` is its final value |
| `old(e)` | `e` at entry (only in `ensures`) |
| `result` | the returned value (only in `ensures`) |
| `12`, `true`, `u32::MAX`, `i32::MIN` | literals and integer bounds |
| `+ - * / %`, unary `-` | integer arithmetic, *mathematical* (no overflow); `/` and `%` round toward zero, as Rust's do |
| `< <= > >= == !=` | comparisons |
| `&& \|\| !`, `a ==> b` | connectives; `==>` is implication, loosest and right-associative |
| `xs.len()`, `xs[i]` | length and element of a `&[T]` parameter |
| `forall(\|j: usize\| e)`, `exists(\|j: usize\| e)` | quantifiers over the values of an integer type |

Parameters may be integers, `bool`, `&T` and `&mut T` of those, and `&[T]` of integers. A
contract over other parameters (an `Option`, a struct) needs the Lean escape hatch.

## The Lean it becomes

Arguments are matched against their `Arg` views (`Statement.lean`), and numbers are read through
the numeric views, as integers:

```lean
pre := fun args => match args with
  | [.shr (.v_array es_xs), .val (.v_int .usize b_i)] =>
      (decide ((Int.ofNat (Bits.toNat b_i)) < (Int.ofNat (Val.len es_xs)))) = true
  | _ => False
```

Unsigned values are read with `Bits.toNat`, signed ones with `Bits.toInt` (two's complement).
Lengths come from `Val.len` and elements from `Val.nth`. An element read outside the slice makes
its comparison false. A quantifier-free clause is a `Bool` stated `= true`, so `decide` evaluates
it; quantifiers are Lean binders over the type's range. `rust/tests/Translate/Specs.lean` proves
what the generated `get` and `incr` contracts mean in plain terms, for example
`incr.spec.post [.mut (.v_int .u32 a)] r [some (.v_int .u32 b)] ↔ b.toNat = a.toNat + 1`.

## The Lean escape hatch

`#[requires_lean("…")]` and `#[ensures_lean("…")]` take a Lean proposition. Each parameter name is
bound to its value (`LambdaHoare.Rust.Llbc.Val`), and `result` to the returned value:

```rust
#[ensures_lean("o = .v_adt .z .v_nil → result = .v_int .u32 (bitsN 32 0)")]
pub fn get_or_zero(o: Option<u32>) -> u32 { … }
```

The text is copied into the contract verbatim and elaborated by Lean, never read by ELPI.

## Spec conformance

For every input the conformance runner draws, each quantifier-free clause is evaluated twice: in
Rust (`spec_eval.rs`, on `i128`) and in Lean (`decide` on the clause's `Spec` in `Check.lean`).
Both use the same entry values, result and final values. Any difference fails the run, and the
Rust evaluation wins. Quantified and `_lean` clauses are printed for review instead.

## Errors

<a id="errors"></a>Spec diagnostics have `"stage": "spec"`:

- `unknown name n in lh::requires; the parameters are xs, i`: the column is in the attribute's text;
- `result is only in lh::ensures`, `old(…) is only in lh::ensures`;
- `not a spec expression: …` (Rust syntax error) or `not in the spec language: …`;
- `specs on macro-generated items are not supported`;
- `the contract does not elaborate`: a `_lean` clause that Lean rejects, with Lean's message and
  position after the attribute's span.
