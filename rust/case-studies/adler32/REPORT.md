# Case study: `adler32` 1.2.0

Published crate, vendored unchanged from crates.io (licence Zlib, `LICENSE`; upstream commit in
`.cargo_vcs_info.json`). The proofs are in `rust/case-studies/Adler32.lean`.

**What a theorem here means.** Each one is about the translated program (`rust/out/adler32/`) under
λHoare's LLBC semantics, given the assumed `std` contracts listed below. The semantics and the
translation are conformance-tested against `rustc` and Miri, not proved equal to them. A function
that is not done has not been shown wrong.

## Public functions: 5 of 8 proved

| function | result | what is proved | assumed `std` contracts |
|---|---|---|---|
| `RollingAdler32::new` | `new_holds` | the state is `a = 1`, `b = 0` | none |
| `RollingAdler32::from_value` | `from_value_holds` | `a` is the low half of the argument, `b` the high half | none |
| `RollingAdler32::hash` | `hash_holds` | returns `b * 65536 + a`, for `a, b < 65521` | none |
| `RollingAdler32::update` | `update_holds` | one Adler-32 step: `a' = (a + x) mod 65521`, `b' = (b + a') mod 65521`, for `a, b < 65521` | `u32_from_u8` |
| `RollingAdler32::remove` | `remove_holds` | `a' = (a - x) mod 65521`, `b' = (b - 1 - size * x) mod 65521`, for `a, b < 65521` and `size ≤ 65521` | `u32_from_u8` |
| `RollingAdler32::from_buffer` | not done | calls `update_buffer` | |
| `RollingAdler32::update_buffer` | not done | `no assumed contract for <[u8] as core::ops::index::Index<Range<usize>>>::index`, `core::slice::<impl T>::iter`, `core::iter::traits::iterator::Iterator::take::<T>` and the iterator's `next` | |
| `adler32` | not done | generic over `std::io::Read`, so not extracted: R2 translates monomorphic instances only | |

Every proved function also cannot panic or have undefined behaviour under its precondition: that is
part of `FnHolds`.

Private functions: `do1` is proved (`do1_holds`, one byte added to both sums). `do2`, `do4`, `do8`
and `do16` are not done; they index a slice by a range. `Default::default` is not extracted.

The missing contracts cannot be written today: these functions return a borrow or an iterator that
holds one, which a trace event has no form for (`rust/docs/std.md#limits`). So **the crate's main loop is not verified**.

## Assumed contracts

`#lh_rs_assumptions update_holds` (the same for `remove_holds` and `do1_holds`):

```
assumed: LambdaHoare.Rust.Std.u32_from_u8 (<u32 as core::convert::From<u8>>::from, rustc nightly-2026-11-25)
```

`new_holds`, `from_value_holds` and `hash_holds` assume nothing.

## A bug found: `remove` with a large `size`

`remove(size, byte)` gives a wrong hash when `size` is well above 65521. The bound `size ≤ 65521` in
`remove_holds` was needed for the proof, and the crate itself shows why:

```rust
self.b = ((self.b + BASE - 1)
    .wrapping_add(BASE.wrapping_sub(size as u32).wrapping_mul(byte)))
    % BASE;
```

For `size > BASE` the subtraction wraps below zero. The sum wraps back only while
`(size - 65521) * byte ≤ b + 65520`; beyond that it is off by `2^32`, which is not a multiple of 65521.

Checked by running the published crate, not only the model: the hash of a window after `remove`
compared with the hash of the same window without its first byte.

| first byte | sizes that agree | sizes that differ |
|---|---|---|
| 255 | up to 65,800 | 66,000, 70,000, 100,000, 200,000 |
| 100 | up to 66,000 | 70,000, 100,000, 200,000 |
| 1 | up to 100,000 | 200,000 |

The crate's own test uses a window of 65,536 bytes, too close to the limit to show it. For
`65521 < size` below that condition the result is right in every size tried, but the theorem does not
cover it. Reported upstream on 2026-12-23: https://github.com/remram44/adler32-rs/issues/24.

## Conformance

`python3 -I scripts/run-case-conformance.py`: the image agrees with the crate, natively and under
Miri, on every seeded input for the five functions, `remove` with large sizes included (seed 0;
counts in `bench/results/R4-cases.json`). `do1` is private, so it is exercised only through the
model. Agreement is evidence on these inputs, not a proof.
