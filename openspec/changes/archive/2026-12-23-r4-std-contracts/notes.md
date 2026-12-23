# Notes on applying R4

## Opaque `std` calls in the case studies (task 1.1), 2026-12-23

Read from the LLBC of the pinned Charon (0.1.343). Overflow intrinsics, `wrapping_*` and `slice::len`
are builtins of R1; `panicking::*` are Charon's panic paths. What is left needs a contract:

| function | needs |
|---|---|
| `adler32`: `new`, `from_value`, `hash` | nothing |
| `adler32`: `update`, `remove`, `do1` | `<u32 as From<u8>>::from` |
| `adler32`: `do2`, `do4`, `do8`, `do16` | slice indexing by `Range<usize>` |
| `adler32`: `update_buffer`, `from_buffer` | the above, `slice::iter`, `Iterator::take`, `IntoIterator::into_iter`, `Take::next` |
| `adler2`: `new`, `default`, `from_checksum` | nothing |
| `adler2`: `checksum` | `<u32 as From<u16>>::from` |
| `adler2`: `write_slice`, `adler32_slice` | refused by the translator |

Neither crate calls `Vec`, `Option` or `checked_*`. Those contracts are still in tasks 2.2 to 2.4, but
no case study tests that they are strong enough for a proof.

## Crates and constants, 2026-12-23

The owner chose `adler2` and `adler32`, and added integer constants to this change
([[decisions#Case studies are adler2 and adler32]],
[[decisions#Integer constants are translated to their literal]]). The scenario that names `fnv` is
conditional on `fnv` being selected; task 6.7 allows the equivalent function of a chosen crate.

## `std` functions that take `&` have no contract, 2026-12-23

Tasks 2.2, 2.3 and 2.5 name `len`, `is_empty`, `index`, `index_mut`, `deref`, `is_some`, `is_none`,
`slice::Iter::next` and `Range::next`. None of them is done. In the trusted semantics an opaque call
sees a `&` argument as `v_sborrow loan path`, without the value, so a contract could say nothing
about the result. `index_mut` and `next` also return borrows, which a trace event cannot carry.
`Range::next` takes `&mut` and could have a contract, but no case study calls it.

Changing this means changing `rust/elpi/lh_rs_sig.elpi`, which is trusted: it needs its own reviewed
change, not a step inside R4. The requirement
("one contract per `std` function that a verified function calls") is met without them.

## The human review (task 2.7)

`rust/docs/std.md` has the checklist, with every box empty. An agent must not tick it. See "Decided by
the agent" below.

## Choices made while applying

- **Specs of the case studies are in Lean**, in `rust/case-studies/Adler32.lean` and `Adler2.lean`, not
  attributes in the crates (task 5.1). R2's contract language has no struct fields, so each
  attribute would be Lean text anyway, and this way the vendored sources are byte for byte the
  published ones. For the same reason there is no `lh.toml`: the inputs are in
  `scripts/run-case-conformance.py`.
- **Tests are in `rust/tests/StdLib/`**, not `rust/tests/Std/`: a module root `Std` clashes with Lean's.
- **Opaque calls are recorded in the image** (`f.opaques`: id, path, types, caller, span). The path
  mapping and the missing-contract error read them; `Names.lean` alone has no span.
- **Contracts are functions.** `computes f` gives `pre` (where `f` answers) and `post` (that answer)
  from one definition, so `_sat`, `check` and `check_iff` are one line each, and the tactic can evaluate
  the contract at symbolic arguments (`Std.computes_use`).
- **`#lh_rs_check_events` counts events inside `pre`** and fails when there are none: a contract with an
  empty `pre` would otherwise pass every event.
- **No third crate** (task 5.4): the owner chose two.
- **`NoAxioms.lean` and `Axioms.lean`**: Track A has an `Axioms` module too, so the walk cannot import
  it by name. `Axioms.lean` imports the walk and runs it on itself.

## Changes in the tactic

- An invariant or precondition that says a list holds integers (`AllTy`) now stops inversion of `Tv`
  and `Dob` on it: `Tv.plain` and `Dob.plain` answer both at once. Without this, `push2` over a vector of
  any length did not finish.
- `rs_nth` rewrites with the plain index first, and with a normalised one only when that fails.
  Normalising always broke `max_index`.
- The loop proofs of R3 are much faster as a result of this change's work: `sum_slice` 30 s (R3: 587 s)
  and `max_index` 114 s (R3: 2802 s). The machine's load differed between the two measurements.

## A bug in `adler32` 1.2.0

`RollingAdler32::remove` gives a wrong hash for a `size` well above 65521. Found because `remove_holds`
needed a bound on `size`, then confirmed by running the crate
(`rust/case-studies/adler32/REPORT.md`). Not reported upstream: that is the owner's decision.

## The `fnv` scenario has no equivalent (task 6.7), 2026-12-23

The scenario "fnv write is panic-free and computes FNV-1a" is about a loop over a byte slice. The chosen
crates' loops (`update_buffer`, `write_slice`) are not verified, and `update_holds` covers one byte. So
nothing verifies the scenario, and it is not tagged as if something did. The second scenario of the
task is tested. Replacing the first by one about `update` is a change of the spec: the owner's decision.

## Decided by the agent, 2026-12-23

Asked about the three open points, the owner answered "do the best guess". So these are the agent's
choices, made with the owner's delegation, and the owner may reverse any of them:

1. **Contract review**: the agent reviewed the 19 contracts against the documentation and source of
   `std`. No person has. The checklist stays empty and the reports say so.
2. **Functions on `&`** (tasks 2.2, 2.3, 2.5): moved out of R4, to a later change of the trusted signature
   ([[decisions#Contracts for functions on shared references wait]]).
3. **The `fnv` scenario** is replaced by one about `adler32`'s `update`. The new one is weaker: one byte, not
   a loop over a slice. No loop of a case study is verified.
4. **The scenario "Assumptions of push2"** now expects `Vec.push u32`, because the contract has the
   element type as an argument (next section).

## The review found two wrong contracts

- `Vec.with_capacity` accepted every capacity. The real function panics above `isize::MAX` bytes, for
  example `Vec::<u32>::with_capacity(1 << 61)`. The recordings had capacities below 64 only, so
  conformance passed. The contract now bounds the bytes, the generator draws such capacities, and
  `events/regressions/vec_with_capacity_overflow.json` refutes the old contract.
- `Vec.push` bounded the number of elements by `2^63`. The limit is on bytes, and a full vector asks for
  twice its capacity, so `u32` vectors panic from `2^60` elements on. The contract now has
  `(len + 1) * 2 * size < 2^63`. No recording can test it: such a vector does not fit in memory.

Both now take the element type and cover integer elements only. `push2`'s precondition got the same
bound. The case studies use neither contract. The lesson for new contracts: conformance tests what the
generator draws, so read the "Panics" section of the documentation too.

## Checks on the vendored crates (task 8.2)

- Their own tests pass natively (`adler2`: 6 unit and 4 doc tests with all features; `adler32`: 4).
- Their own tests under Miri: **not completed**. `adler2`'s use megabyte inputs, and the run was stopped after
  28 minutes; `adler32`'s was not started. `scripts/run-case-conformance.py` does run both crates
  under Miri, on the functions that are proved.
- `cargo fmt --check` fails on `adler32` and `cargo clippy -D warnings` reports 4 errors in `adler2`. Both are
  upstream's code, vendored unchanged, so they were left alone.
