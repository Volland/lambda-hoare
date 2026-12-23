# Case study: `adler2` 2.0.1

Published crate, vendored unchanged from crates.io (licence 0BSD OR MIT OR Apache-2.0, the `LICENSE-*`
files; upstream commit in `.cargo_vcs_info.json`). The proofs are in `rust/case-studies/Adler2.lean`.

**What a theorem here means.** Each one is about the translated program (`rust/out/adler2/`) under
λHoare's LLBC semantics, given the assumed `std` contracts listed below. The semantics and the
translation are conformance-tested against `rustc` and Miri, not proved equal to them. A function
that is not done has not been shown wrong.

## Public functions: 3 of 6 proved

| function | result | what is proved | assumed `std` contracts |
|---|---|---|---|
| `Adler32::new` | `new_holds` | the state is `a = 1`, `b = 0` | none |
| `Adler32::from_checksum` | `from_checksum_holds` | `a` is the low half of the argument, `b` the high half | none |
| `Adler32::checksum` | `checksum_holds` | returns `b * 65536 + a`, for every state | `u32_from_u16` |
| `Adler32::write_slice` | not done | refused by the translator: `PlaceKind::Global` (computed constants, `src/algo.rs:63` and `:72`) and `CastKind::Unsize` (`src/algo.rs:93` and `:96`) are outside R1 | |
| `adler32_slice` | not done | refused for the same reasons: it calls `write_slice` | |
| `adler32` | not done | generic over `BufRead`, so not extracted: R2 translates monomorphic instances only | |

Every proved function also cannot panic or have undefined behaviour under its precondition: that is
part of `FnHolds`.

Trait methods: `Default::default` is proved (`default_holds`, the same state as `new`).
`Hasher::finish` and `Hasher::write` are not extracted. The private `algo::compute`, which does the
checksum's work, is refused as above; the operators of `algo::U32X4` translate but are not proved.

So **the checksum computation of this crate is not verified**, only how its state is built and read.

## Assumed contracts

`#lh_rs_assumptions checksum_holds`:

```
assumed: LambdaHoare.Rust.Std.u32_from_u16 (<u32 as core::convert::From<u16>>::from, rustc nightly-2026-11-25)
```

`new_holds`, `default_holds` and `from_checksum_holds` assume nothing.

## Conformance

`python3 -I scripts/run-case-conformance.py`: the image agrees with the crate, natively and under
Miri, on every seeded input for the four proved functions (seed 0; counts in
`bench/results/R4-cases.json`). Agreement is evidence on these inputs, not a proof.
