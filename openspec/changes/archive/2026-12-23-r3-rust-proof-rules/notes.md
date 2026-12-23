# R3 notes: decisions made while applying

Decisions taken during implementation, as the owner's goal of 2026-12-23 asks ("make reasonable
decisions yourself and record them"). Owner decisions taken earlier are in `tasks.md` 1.3 and in
`tg.md/decisions.md`.

## Scenario corrections

- **sum_slice invariant**: the scenario said `s < 1000 * i`, false at `i = 0` (both sides 0). It
  now says `s ≤ 999 * i`, which follows from every element being below 1000. No program spec
  changed.
- **Six example functions**: the scenario named only `rust/tests/Proof/Examples.lean`; the two
  functions with loops live in `rust/tests/Proof/Loops.lean`, which the scenario now names too. The
  six theorems it requires are unchanged.
- **Rust certificates**: the requirement text was over strict validation's length limit; the type
  details moved into a new scenario, *Certificate types*, with the same content.

## Proof machinery

- **Proof terms sealed per statement, no info trees, no error recovery** (`Proof/Tactic.lean`,
  `Proof/Plan.lean`): without them a loop proof did not finish assembling in 25 minutes, and a
  failed nested `by` could stand in as `sorry` inside `first`. See CHANGELOG.
- **Unclosed invariant leaves are goals**: `finishInv` once dropped leaves no closer proved,
  reporting "0 goals left" while the term had a hole; it now keeps them.
- **View helpers are untrusted lemmas in `Proof/Cert.lean`** (`Val.sumTo`, `Val.eltI`,
  `Val.IsMaxTo`); `IsMaxTo` is irreducible so the tactic's unfolding keeps it whole. The post
  lemmas `Val.isMaxTo_forall_i32`/`_zero_i32` restate the contract translator's output for `i32`.
- **Heartbeats**: `max_index_holds` needs about twice `sum_slice`'s work; it runs with
  `maxHeartbeats 80000000`. Loops.lean builds in about 30 minutes on the development machine.

## Opaque calls (task 3.2)

- The design's `Wp.opaque` is `Wp.call_rel` (owner's route decision of 2026-12-21: relations over
  `Callk`, answers from the trace under `TraceOk ext`). `lh_rs_wp` checks before planning that every
  opaque function the body calls has a contract in `ext`, and fails naming it otherwise
  (`checkOpaqueContracts`, `Proof/Plan.lean`).
- After the trace answers a call, `useTrace` (`Proof/Tactic.lean`) turns `TraceOk ext` into the
  contract's postcondition for that answer. It is used only when `trivial` proves the precondition.
- The "contract that admits panics" scenario names `vec_pop`, which no example calls. The tests
  (`rust/tests/Proof/Errors.lean`) use `callG`, a hand-written image of
  `fn f(x: u32) -> u32 { g(x) }` with `g` opaque: proved when the contract fixes the answer, left
  open at the panic when the contract admits one, refused when there is no contract.
- **Not covered: `push2` by `lh_rs_wp`.** Its `&mut` reborrow of a vector with symbolic contents
  exhausts the heartbeats in `rs_inv`, before the call is reached. No R3 scenario asks for it;
  `push2_holds` stays proved by direct inversion. R4's `Vec` contracts will need this.

## Failure reports (task 4.2)

- Every goal `lh_rs_wp` leaves is reported with where it came from: the `Wp` rule whose premise is
  open, the certificate entry `invs[k]` (on entry or preserved), or the outcome against the spec's
  post, with an anchor in `rust/docs/proof.md`. The report says it is not a claim that the function
  is incorrect.
- The design dropped the spec from the certificate (owner's route), so the overflow scenario's
  "certificate entry `incr.cert.spec.pre`" becomes the spec's precondition; the rule is `Wp.assert`
  (there is no `Wp.assert_ok`).
- A fault is reported at the rule whose statement raises it (`Wp.assert` for an overflow check), a
  return at the post, an invariant at its certificate entry.

## Certificate search (task 3.3)

- The search runs in Lean (`lh_rs_wp candidates := c`), not by ELPI backtracking as the design's
  *Sides* says: a candidate succeeds or fails only when Lean closes the premises.
- Depth is the number of candidates tried (default 64). The time budget defaults to 3600 s, not the
  scenario's 10 s: one candidate of a loop function takes minutes. Both can be set per call.
- `max_index_holds` is itself proved through the search with `[weak, cert]`, which verifies the
  *Second candidate* scenario without a second 18-minute proof.

## Requirement wording aligned with the route (2026-12-23)

The delta spec still named the first design's constructors. It now names what is built, on the
owner's route decision of 2026-12-21. No program spec changed.

- *WP rules over LLBC*: `WpBlock` is `Wp.seq` and `WpCases`; `Wp.opaque` is `Wp.call_rel`; premises
  are the exported relations, not `Proof/Eval.lean`'s evaluators.
- *Opaque-call rule*: the contract is used through `TraceOk ext`. A callee with no contract is
  refused by the tactic, before planning, not by a premise of the rule.
- *Overflow is not provable away*: rule `Wp.assert`. The report shows the outcome `fk_overflow`, not
  the arithmetic goal `a + 1 < 2 ^ 32`.
- *Certificate search*: `inv_weak` fails at `Wp.assert`, since LLBC checks bounds by an assertion,
  not in the assignment. The failure text shows the outcome, not the arithmetic goal.

