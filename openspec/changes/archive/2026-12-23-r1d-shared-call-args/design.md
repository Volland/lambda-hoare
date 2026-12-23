## Context

`fcall_opaque : fcall F G fd_opaque As S C <- opq G As S C` compares the head event's arguments with `As`. For `v.is_empty()` with `v: &Vec<u32>`, `As` is `v_cons (v_sborrow L P) v_nil`. The vector is in the state, which a `Contract` does not see.

`bi_len` already does what is missing: `lenv_sborrow` reads through the borrow with `rdloc S (lc_shr L P)`.

## Goals / Non-Goals

**Goals:** a contract can state its result in terms of the value behind a `&`; the smallest possible change of the trusted rules.

**Non-Goals:** returned borrows; borrows nested inside structs or `Option`; interior mutability.

## Decisions

### D-R1d.1 Event arguments show the value behind a `&` ([[decisions#Event arguments show the value behind a shared borrow]])

`cargs As S R` walks the arguments. A top-level `v_sborrow L P` becomes `strip V`, where `rdloc S (lc_shr L P)` reads `V`. Any other argument is kept. A failed read is the call's fault. Then `opq` matches the event against the views, and `outs` still gets the original `As`, because it needs the loans of the `&mut` arguments.

Rust freezes the value behind a `&` for the length of the call, so showing it once is enough. This holds for safe code without interior mutability, which R1 already excludes.

Alternatives:

- **A new value `v_ref V`** in events. It keeps `&T` and `T` apart, but every judgment over values needs a clause for it. A contract is written for one function, whose signature already says which argument is a `&`.
- **Give contracts the state.** `Contract.pre` and `post` would take `St`, which changes `Statement.lean` and every contract.
- **Make `Vec::len` and the rest builtins.** `bi_len` would even work for `Vec::len` today. But a builtin's meaning is part of the trusted rules and `#lh_rs_assumptions` does not list it, so an assumption about `std` would become invisible.

### Nested borrows stay as they are

`Option<&T>` or a struct with a `&` field still shows the loan. A contract that needs the value inside cannot be written, and the call is reported as without a contract, as now.

## Risks / Trade-offs

- **[The trusted rules change]** → the owner reviews the diff of the signature and of the export before the proofs are repaired; R1's and R2's conformance runs must agree on every input, as before.
- **[A view hides which loan was passed]** → no contract can depend on a loan's identity. That is wanted: `std` functions do not promise it.
- **[Determinism and totality proofs break]** → `gen-exec-facts.py` regenerates the uniqueness theorems; `cargs` gets its own by the same generator.
- **[Proofs get slower]** → `cargs` adds inversions per opaque call; measure `update`, `remove` and `push2` before and after.

## Migration

Task 2 stops for review after the signature and the export. Nothing else is touched until it is approved. To go back, revert the change: no committed event contains a `&` argument.

## Open Questions

None. Settled by the owner on 2026-12-23: this change covers `&` arguments only. Returned borrows, and with them `adler32`'s main loop, wait for a later change.
