# Proving Rust functions: `lh_rs_wp`

`lh_rs_wp` proves goals of the form `FnHolds ext F g spec`: function `g` of table `F` meets `spec`,
under the assumed contracts `ext`. A theorem it proves is about the program under our LLBC
semantics, which is conformance-tested against rustc and Miri; it is not about rustc's output.
A failure is never a claim that the function is incorrect.

```lean
theorem incr_holds : FnHolds (fun _ => none) incr.table incr.id incr.spec := by
  lh_rs_wp                                          -- no loop, no certificate
theorem sum_slice_holds : FnHolds (fun _ => none) sum_slice.table sum_slice.id sum_slice.spec := by
  lh_rs_wp cert := sum_slice.cert                   -- one invariant per loop
theorem max_index_holds : FnHolds (fun _ => none) max_index.table max_index.id max_index.spec := by
  lh_rs_wp candidates := max_index.candidates       -- several certificates, tried in order
```

## How it works

1. The table is printed in the signature's syntax and `rust/elpi/lh_rs_proof.elpi` answers a plan:
   the `Wp` rule for each statement, with loops numbered in pre-order.
2. Lean applies the rules. The assertion between two statements is found by unification.
3. The premises are the exported relations. `rs_inv` inverts them on the symbolic state, and
   `rs_arith` closes the arithmetic from forward facts about the machine operations.
4. Every outcome the function can end in is checked: a fault must be impossible, a return must meet
   the postcondition.
5. The kernel checks the term. ELPI, the tactic and the certificates are untrusted.

## Writing a certificate

A certificate is a `FnAnn` in `rust/certs/<function>.lean`. It holds the loop invariants, in the
order the loops appear in the body, and nothing else: no assertion between statements.

An invariant takes the arguments, the state when the loop is entered, and the state at the loop's
head (before the guard). Match the arguments to name a slice's elements:

```lean
def sum_slice.cert : FnAnn where
  invs := [fun args _ τ => match args with
    | [.shr (.v_array es)] => ∃ s i, LocalIs τ 2 (.v_int .u32 s) ∧ LocalIs τ 3 (.v_int .usize i) ∧
        s.len = 32 ∧ i.len = 64 ∧ i.toNat ≤ es.len ∧ s.toNat = es.sumTo i.toNat ∧
        s.toNat ≤ 999 * i.toNat
    | _ => False]
```

- `LocalIs τ k v`: local `k` holds `v`. Local 0 is the return slot, then the parameters, then the
  other locals in LLBC order. Say something about every local the loop body writes and reads.
- `s.len = 32`: the width of the integer. State it for each integer local.
- `i.toNat ≤ es.len`: with the guard's negation, this gives `i = len` at the exit.
- `s.toNat = es.sumTo i.toNat`: what the loop has computed so far.
- `s.toNat ≤ 999 * i.toNat`: why `s + xs[i]` does not overflow. Use `≤`: `s < 1000 * i` is false at
  `i = 0`.

Other helpers in `Proof/Cert.lean`: `es.eltI j` (element `j` as a signed number) and
`es.IsMaxTo k m` (element `m` is a largest of the first `k`).

Slots the body never writes keep their values from the loop's entry, so the invariant need not
mention them.

## Trying several certificates

`lh_rs_wp candidates := c (depth := n) (time := s)` takes `c : RsCandidates`, a list of functions by
number with their candidate certificates. It tries them in order, each from a clean state and with
its own `maxHeartbeats`, and stops a candidate at the first goal it cannot close. The budget is at
most `n` candidates (default 64) and `s` seconds (default 3600). Time is checked before each
statement, so one long step can overrun it.

On success it reports the candidate used and where the earlier ones failed. If none works, the error
lists each one tried.

## Reading a failure

Each goal left is printed with its hypotheses, where it comes from (`at:`), and the outcome.

### assert

A fault that a statement can raise was not refuted: an overflow, an index out of bounds, a division
by zero. The outcome names it, such as `o_fault (f_panic fk_overflow)`. Strengthen the precondition,
or the loop invariant that should bound the values.

### loop

The certificate's invariant `invs[k]` does not hold when the loop is entered, or one pass of the
body does not preserve it. The goal is the conjunct that failed.

### post

The function returns, but its result was not shown to meet the postcondition. After a loop this
usually means the invariant says too little about the result.

### opaque

The body calls a function with no body in the table, and `ext` has no contract for it. No rule
proves such a call: the trace may answer it with a panic. Add a contract to `ext`; it is then a
hypothesis of the theorem. For a `std` function the message is `no assumed contract for <path>`, with
the caller and the span; `rust/docs/std.md#adding` says what to do.

### call_rel

A call answered by the trace. Its contract's postcondition is used when its precondition is trivially
true. A contract written with `computes` is evaluated at the call's arguments. An open goal with outcome `o_fault (f_panic fk_explicit)` means that the contract admits a panic.

### absurd

The body can reach `panic!`, `unreachable_unchecked` or a match with no case for the value. The
proof must show that the statement is not reached.

### assign

A premise of an assignment: the value read, or the place written, was not resolved. The same applies
to `live`, `dead`, `drop`, `mention`, `nop`, `brk`, `cont` and `ret`.

## Limits

- A struct or enum argument needs its shape in `pre`: `match` on the constructor, as
  `checksum.spec` in `rust/case-studies/Adler2.lean` does. `ArgsTy` alone leaves the value opaque to
  the tactic, and the proof does not finish.
- Loops that carry reborrows are out of scope.
- Loop proofs are the slowest: `sum_slice` takes about 30 seconds and `max_index` about two
  minutes on the development machine.

## Tracing the tactic

These environment variables name a file that the tactic appends to: `LH_RS_TIMES` (time per step),
`LH_RS_ARITH` (goals given to `rs_arith`), `LH_RS_GOAL` (open goals) and `LH_DET_TRACE` (each
inversion).
