# The LLBC semantics (R1)

This is how λHoare gives meaning to safe Rust. Charon lowers a crate to LLBC, its structured
intermediate language. `rust/elpi/lh_rs_sig.elpi` gives one rule per LLBC construct, as an LF
signature. `scripts/export-llbc.py` exports that signature to Lean as
`rust/LambdaHoareRust/Llbc.lean`.

The trusted base is that export plus `rust/LambdaHoareRust/Statement.lean`, the definitions that
Track B theorems state.

A theorem is about a program *under this semantics*. Conformance against rustc and Miri
(`rust/tests/conformance/run.py`) tests the semantics but does not prove it adequate.

## Values

| Constructor | Meaning |
|---|---|
| `v_bot` | Nothing there: uninitialised, moved out, or dead. |
| `v_bool K` | A boolean. `K` is the bit `k0` or `k1`. |
| `v_int T B` | An integer of type `T` (`u8`…`u128`, `i8`…`i128`, `usize`, `isize`). `B` is its two's-complement bit pattern, `bnil` or `bc K B`, little-endian and exactly the type's width long. |
| `v_adt N Fs` | A struct, tuple or enum value: variant `N` (`z` for a struct) with field list `Fs`. |
| `v_array Vs` | An array or slice. |
| `v_box V` | A `Box`, owned in place. |
| `v_mloan L` | The lender of the live `&mut` borrow `L`. Its value travels in the borrow. |
| `v_mborrow L V` | `&mut` borrow `L`, carrying the borrowed value `V`. |
| `v_sloan Ls V` | A value lent shared to the borrows in `Ls`. |
| `v_sborrow L P` | Shared borrow `L` of the path `P` inside the lent value. |

A state is `st_mk Frames Next Trace`:
- `Frames` is a list of frames, innermost first, each a list of locals.
- `Next` is the next loan number.
- `Trace` holds the answers of opaque calls still to come.

## Loans

Reading a place through `v_mloan L` first ends loan `L` (`end_loan`). Ending a loan finds the
borrow `v_mborrow L V`, takes `V` back into the lender and kills the borrow. Writing does the
same.

A shared loan ends when its value is moved out or written. When a frame is popped, its locals are
released (`rel`). Released borrows give their values back to their lenders in the caller.

## Outcomes

A statement's outcome is one of these:
- `o_ok`, `o_ret`, `o_break N` or `o_continue N`;
- `o_fault F`;
- `o_env`, when an opaque call was not answered.

A call's result is `co_ret`, `co_fault` or `co_env`.

Faults are `f_panic K` and `f_stuck`. The panic kind `K` is `fk_bounds`, `fk_overflow`,
`fk_neg_overflow`, `fk_div_zero`, `fk_rem_zero`, or `fk_explicit` (`panic!` or a panicking
trace answer). `f_stuck` covers every state the rules do not accept. Each such state has an
explicit rule, so a missing derivation never stands for a failure.

`#lh_rs_run` names the rule that produced a fault or `o_env`. The rules are listed below.

### read_place_bot

Copying a place that holds `v_bot` is stuck. That place was uninitialised, moved out or dead.
In safe Rust, rustc's borrow checker rejects such a program.

### move_place_bot

Moving a place that holds `v_bot` is stuck, for the same reason.

### overflow_panic

An arithmetic result under `OverflowMode::Panic` that does not fit its type panics with
`fk_overflow`. `-i32::MIN` and `i32::MIN / -1` fall under this rule too. This is rustc with
`overflow-checks = true`.

### overflow_ub

The same overflow under `OverflowMode::UB` (for example `unchecked_add`) is stuck.

### shift_overflow_panic

A shift by the type's width or more panics with `fk_overflow`.

### zdiv_panic

Division or remainder by zero panics with `fk_div_zero` or `fk_rem_zero`.

### assk_panic

An `Assert` whose condition is not the expected value panics with the assert's kind. A bounds
check gives `fk_bounds`, and an overflow check after `add_with_overflow` gives `fk_overflow`.

### call_opaque_env

The run calls a function without a body, and the trace is empty or its head event names another
function or other arguments. The environment did not answer, so the run ends in `o_env`. This is
not a fault: `Safe` and `FnHolds` allow it.

### opk_panic

The trace answered an opaque call with `r_panic`, so the call panics with `fk_explicit`.

### retc_break

A `Break N` deeper than the enclosing loops reached the function's end, which is stuck.
`retc_continue` and `retc_ok` cover a `Continue` and a body without a `Return` in the same way.

### exec_switch_nomatch

A `Switch` without a fallback met a value that none of its cases matches. This is stuck.

### exec_ub

The program executed `UndefinedBehavior` (for example `unreachable_unchecked`). This is stuck.

## Opaque calls and the trace

A trace is a list of events `ev G Args Ret Outs`. Each one answers one call to function `G`:
- `Args` are the arguments it expects. For a top-level `&` argument this is the value behind it, with
  loan markers removed (`argview`); any other argument is itself. A `&` that cannot be read is a fault;
- `Ret` is `r_val V` or `r_panic`;
- `Outs` are the new values behind the call's top-level `&mut` arguments, in order.

`Statement.lean`'s `TraceOk ext` says that every answer to a contracted function respects its
contract. `FnHolds` quantifies over every such trace. Assumed contracts are hypotheses of the
theorems that use them, never axioms.

The builtins are `bi_len`, `bi_box_new`, `bi_wadd`/`bi_wsub`/`bi_wmul` and
`bi_addo`/`bi_subo`/`bi_mulo`. Their meaning is structural, so they consume no event.

## Reading the export

Each family `fam` of the signature becomes `LambdaHoare.Rust.Llbc.Fam`, an inductive type (syntax)
or an inductive `Prop` (a judgment). Each constant becomes a constructor with the same name.

`lf_certify LambdaHoare.Rust.Llbc thm lp%{ goal }%` runs a goal and declares `thm` as a term of
the exported judgment. Lean's kernel checks that term. `rust/tests/Certified.lean` has examples.
