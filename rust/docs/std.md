# Assumed contracts for `std` (R4)

Track B verifies a crate's own code. A call into `std` has no body in the function table, so the
semantics answers it from the trace, and the proof needs a contract for it. The contracts are in
`rust/LambdaHoareRust/Std/`. They are **hypotheses**: a theorem `FnHolds ext F g spec` says
"if every `std` call behaves as `ext` says, then `g` meets `spec`". No contract is an axiom.

What supports a contract:

- **a satisfiability theorem** `c_sat`: every call its `pre` admits has an allowed answer, so the
  hypothesis cannot hide a contradiction there;
- **conformance**: 200 seeded calls of the real function per contract and type, natively and under
  Miri, checked by `c.check` in Lean. This is evidence on those inputs. It is not a proof;
- **human review**: the checklist below.

`#lh_rs_assumptions thm` prints the contracts a theorem assumes, with their Rust paths.

## The library

| contract | Rust function | answer |
|---|---|---|
| `Vec.new` | `Vec::new` | the empty vector |
| `Vec.with_capacity` | `Vec::with_capacity`, integer elements | the empty vector; `pre` excludes capacities over `isize::MAX` bytes |
| `Vec.push` | `Vec::push`, integer elements | the element is appended, unit result; `pre` leaves room for the capacity to double |
| `Vec.pop` | `Vec::pop` | the last element, or `None` when empty |
| `Option.unwrap`, `Result.unwrap` | `unwrap` | the value; `pre` excludes `None` and `Err` |
| `Option.unwrap_or`, `Result.unwrap_or` | `unwrap_or` | the value or the default |
| `Option.ok_or` | `Option::ok_or` | `Ok(value)` or `Err(argument)` |
| `Vec.len`, `Vec.is_empty` | the same, on `&self` | the number of elements; whether there is none |
| `Option.is_some`, `Option.is_none` | the same, on `&self` | which variant the option is |
| `Result.is_ok`, `Result.is_err` | the same, on `&self` | which variant the result is |
| `u32_from_u8`, `u32_from_u16` | `u32::from` | the same number |
| `checked_add`, `checked_sub`, `checked_mul` | the same, on every integer type | `Some(exact result)` when it fits, else `None` |
| `saturating_add`, `saturating_sub` | the same, on every integer type | the exact result, clamped to the type |
| `abs` | `abs`, on signed types | the absolute value; `pre` excludes `MIN` |
| `Cmp.min`, `Cmp.max` | `core::cmp::min`, `core::cmp::max` on integers | the smaller, the larger |

Not modelled: allocation failure (the program aborts), the effects of dropping a value, and the time or memory a call takes.

## Using them

```lean
def update.ext : ExtContract := std_ext% update.opaques
theorem update_holds : FnHolds update.ext update.table update.id update.spec := by lh_rs_wp
```

`cargo lh translate` writes `f.opaques`, the opaque calls `f` reaches. `std_ext%` asks
`rust/elpi/lh_rs_std.elpi` for the contract of each path and builds the table. `ext_table% [7 ↦ c]`
builds one by hand. Both refuse a contract without a `_sat` theorem.

<a id="adding"></a>
## Adding a contract

The error `no assumed contract for <path> (called in <function> at <span>)` names what is missing.

1. **Model.** In the file of the `std` module, write a function `cF : Val → Option (Val × Val)` from
   the arguments to the result and the new values behind `&mut` arguments, and `none` where the
   contract promises nothing (a call that panics, for instance). Give the Rust path in the docstring.
2. **Contract.** `def c : Contract := computes cF`, then `c_sat`, `c.check` and `c.check_iff`, each
   one line, as for the contracts already there.
3. **Path.** Add one clause to `rust/elpi/lh_rs_std.elpi`, headed by the contract's name. The path is
   the one in the error message.
4. **Panics.** Read the "Panics" section of the function's documentation, and make the generator draw
   calls at that limit. The first `with_capacity` was wrong there and passed every recorded event.
5. **Conformance.** Add a test to `rust/tests/std-conformance/tests/events.rs` and run
   `python3 -I scripts/run-std-conformance.py`. It fails for a mapped contract without events. When an
   event fails, the real `std` wins: fix the contract, and keep the event in `events/regressions/`.
6. **Mapping test.** Call the function in `rust/tests/fixtures/r4` and translate it again.
7. **Audit.** Add the theorems to `rust/tests/Axioms.lean`.
8. **Review.** Add a line to the checklist below, and leave its box empty for the reviewer.

<a id="limits"></a>
## Limits

A contract sees the value behind a `&` argument (R1d), so in a model `&T` and `T` look the same: the
function's signature tells them apart. Only the argument's own `&` is opened. A `&` inside a struct or
an `Option` is still a loan, and a contract can say nothing about the value behind it.

A trace event has no form for a borrow into an argument. So functions that **return a borrow** have no
contract, and none can be written without changing the trusted semantics:

- `Index::index`, `IndexMut::index_mut`, `Deref::deref`, and slice indexing by a range;
- `slice::iter`, `Iter::next`.

A function that calls one of these is reported as not done.

## Review checklist

For each contract, the reviewer compares the model with the documentation of the Rust function and
asks: is the result right for every argument `pre` admits? Does `pre` exclude every call that
panics? Is anything promised that `std` does not document?

**Status: reviewed by the agent on 2026-12-23, not by a person.** An empty box means that no person has
reviewed the contract. The agent read each model against the documentation and source of `std` and
found two wrong bounds, in `with_capacity` and `push`, now fixed. It found nothing wrong in the others.
It also assumes a 64-bit target (`usize` has 64 bits in the semantics).

- [ ] `Vec.new` (`Std/Vec.lean`)
- [ ] `Vec.with_capacity`: at most `isize::MAX` bytes; an allocation that fails is not modelled
- [ ] `Vec.push`: `(len + 1) * 2 * size < 2^63`
- [ ] `Vec.pop`
- [ ] `Option.unwrap` (`Std/Option.lean`)
- [ ] `Option.unwrap_or`
- [ ] `Option.ok_or`
- [ ] `Result.unwrap` (`Std/Result.lean`)
- [ ] `Result.unwrap_or`
- [ ] `Vec.len`: `pre` excludes a length of 2^64 or more, which no vector has
- [ ] `Vec.is_empty`
- [ ] `Option.is_some`
- [ ] `Option.is_none`
- [ ] `Result.is_ok`
- [ ] `Result.is_err`
- [ ] `u32_from_u8` (`Std/Int.lean`)
- [ ] `u32_from_u16`
- [ ] `checked_add`, at every integer type
- [ ] `checked_sub`, at every integer type
- [ ] `checked_mul`, at every integer type
- [ ] `saturating_add`, at every integer type
- [ ] `saturating_sub`, at every integer type
- [ ] `abs`, at every signed type: `pre` excludes `MIN`, which panics or wraps by build profile
- [ ] `Cmp.min` (`Std/Cmp.lean`), on integers
- [ ] `Cmp.max`, on integers
