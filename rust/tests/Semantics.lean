import Certified
import Images

/-! Theorems over `Statement.lean` from certified runs. Each is about the image under our semantics
(conformance-tested against rustc and Miri), not about the Rust source; not refuted is not correct. -/

namespace LambdaHoare.Rust
open LambdaHoare.Rust.Llbc

/-- A statement with a faulting run is not `Safe`, whatever the postcondition. -/
theorem not_safe_of_fault {F : Fntable} {s : Stmt} {st : St} {Q : Outcome → Prop} {f : Fault}
    (h : Exec F s st (.o_fault f)) : ¬ Safe F s st Q := by
  intro hs
  rcases hs _ h with h' | ⟨_, h'⟩
  · cases h'
  · exact h' f rfl

-- @tg: verifies:: [[openspec:rs-semantics#Statement file#Safe is not vacuous for a stuck image]]
/-- Moving local 1 and then copying it is stuck, so the body is not `Safe`, even for `True`. -/
theorem moved_not_safe : ¬ Safe .ft_nil Images.moved.body Images.moved.frame (fun _ => True) :=
  not_safe_of_fault moved_body

/-- `n : u32`. -/
def u32 (n : Nat) : Val := .v_int .u32 (bitsN 32 n)

/-- The test contract of `Vec::<u32>::push` (function 1): no precondition; it returns `()`
without panicking and its `&mut` argument then holds the vector with the pushed value appended.
A hypothesis, written for this test; not a model of `std`. -/
def vecPushExt : ExtContract
  | .s .z => some
    { pre := fun _ => True
      post := fun args r outs => ∀ xs x, args = vlist [.v_mborrow (num 1) (.v_array (vlist xs)), x] →
        r = .r_val (.v_adt .z .v_nil) ∧ outs = vlist [.v_array (vlist (xs ++ [x]))] }
  | _ => none

/-- `push2`'s specification: called on a `&mut` to a `Vec<u32>`, it leaves `2` appended to it.

The precondition admits `u32` elements only (owner's decision, 2026-12-18). Regression note: with
any `Val` as element it is false. ELPI finds that with the vector `[v_mloan 0]` (or `[v_mloan 1]`)
and a `TraceOk` trace the call ends in `co_fault f_stuck`, so `push2_holds` would not hold. -/
def push2Spec : Spec where
  pre args := ∃ ns : List Nat, args = [.mut (.v_array (vlist (ns.map u32)))]
  post args _ finals := ∀ xs, args = [.mut (.v_array (vlist xs))] →
    finals = [some (.v_array (vlist (xs ++ [u32 2])))]

/-- The trace of a state. -/
def traceOf : St → Trace
  | .st_mk _ _ tr => tr

-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#A panicking answer breaks FnHolds]]
/-- Without a contract for `vec_push`, a trace may answer it with a panic, and `push2` then
panics: `FnHolds` fails. -/
theorem push2_not_holds_without_contract : ¬ FnHolds (fun _ => none) Images.push2_panic.table (num 0) push2Spec := by
  intro h
  have htr : TraceOk (fun _ => none) (traceOf Images.push2_panic.entry) := by
    simp [traceOf, Images.push2_panic.entry, TraceOk]
  have hc := h [.mut (.v_array (vlist [u32 1]))] _ ⟨[1], rfl⟩ htr _ push2_panic_run
  rcases hc with hc | ⟨_, _, hc, _⟩ <;> cases hc

/-! `Safe` for `get` (R1b): the body of `get` on `xs = [1, 2]`, `i = 1`, from the state its call
creates (the caller's frame under the callee's, as `fcall_body` builds it), returns `2`. -/

/-- The table of image `get_in`. -/
def getIn.table : Fntable := (.ft_body .z (.s (.s (.s (.s (.s .z))))) (.s_seq (.s_assign (.pl_local (.s (.s (.s .z)))) (.rv_use (.op_copy (.pl_meta (.pl_local (.s .z)))))) (.s_seq (.s_assign (.pl_local (.s (.s (.s (.s .z))))) (.rv_bin .bo_lt (.op_copy (.pl_local (.s (.s .z)))) (.op_copy (.pl_local (.s (.s (.s .z))))))) (.s_seq (.s_assert (.op_move (.pl_local (.s (.s (.s (.s .z)))))) .k1 .fk_bounds) (.s_seq (.s_assign (.pl_local .z) (.rv_use (.op_copy (.pl_index (.pl_deref (.pl_local (.s .z))) (.s (.s .z)))))) .s_return)))) .ft_nil)

/-- The body of `get`. -/
def getIn.body : Stmt := (.s_seq (.s_assign (.pl_local (.s (.s (.s .z)))) (.rv_use (.op_copy (.pl_meta (.pl_local (.s .z)))))) (.s_seq (.s_assign (.pl_local (.s (.s (.s (.s .z))))) (.rv_bin .bo_lt (.op_copy (.pl_local (.s (.s .z)))) (.op_copy (.pl_local (.s (.s (.s .z))))))) (.s_seq (.s_assert (.op_move (.pl_local (.s (.s (.s (.s .z)))))) .k1 .fk_bounds) (.s_seq (.s_assign (.pl_local .z) (.rv_use (.op_copy (.pl_index (.pl_deref (.pl_local (.s .z))) (.s (.s .z)))))) .s_return))))

/-- The state `get`'s body starts in: its frame (return slot, `xs`, `i`, two temporaries) over
the caller's. -/
def getIn.start : St := (.st_mk (.fr_cons (.v_cons .v_bot (.v_cons (.v_sborrow .z .rp_nil) (.v_cons (.v_int .usize (.bc .k1 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 .bnil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.v_cons .v_bot (.v_cons .v_bot .v_nil))))) (.fr_cons (.v_cons .v_bot (.v_cons (.v_sloan (.ns_cons .z .ns_nil) (.v_array (.v_cons (.v_int .u32 (.bc .k1 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 .bnil))))))))))))))))))))))))))))))))) (.v_cons (.v_int .u32 (.bc .k0 (.bc .k1 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 (.bc .k0 .bnil))))))))))))))))))))))))))))))))) .v_nil)))) .v_nil)) .fr_nil)) (.s .z) .tr_nil)

-- The body's run, certified by ELPI and checked by the kernel.
lf_certify LambdaHoare.Rust.Llbc get_in_body lp%{ exec (ft_body z (s (s (s (s (s z))))) (s_seq (s_assign (pl_local (s (s (s z)))) (rv_use (op_copy (pl_meta (pl_local (s z)))))) (s_seq (s_assign (pl_local (s (s (s (s z))))) (rv_bin bo_lt (op_copy (pl_local (s (s z)))) (op_copy (pl_local (s (s (s z))))))) (s_seq (s_assert (op_move (pl_local (s (s (s (s z)))))) k1 fk_bounds) (s_seq (s_assign (pl_local z) (rv_use (op_copy (pl_index (pl_deref (pl_local (s z))) (s (s z)))))) s_return)))) ft_nil) (s_seq (s_assign (pl_local (s (s (s z)))) (rv_use (op_copy (pl_meta (pl_local (s z)))))) (s_seq (s_assign (pl_local (s (s (s (s z))))) (rv_bin bo_lt (op_copy (pl_local (s (s z)))) (op_copy (pl_local (s (s (s z))))))) (s_seq (s_assert (op_move (pl_local (s (s (s (s z)))))) k1 fk_bounds) (s_seq (s_assign (pl_local z) (rv_use (op_copy (pl_index (pl_deref (pl_local (s z))) (s (s z)))))) s_return)))) (st_mk (fr_cons (v_cons v_bot (v_cons (v_sborrow z rp_nil) (v_cons (v_int usize (bc k1 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 bnil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (v_cons v_bot (v_cons v_bot v_nil))))) (fr_cons (v_cons v_bot (v_cons (v_sloan (ns_cons z ns_nil) (v_array (v_cons (v_int u32 (bc k1 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 bnil))))))))))))))))))))))))))))))))) (v_cons (v_int u32 (bc k0 (bc k1 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 (bc k0 bnil))))))))))))))))))))))))))))))))) v_nil)))) v_nil)) fr_nil)) (s z) tr_nil) O }%

/-- The return slot of the innermost frame. -/
def ret (st : St) : Val := (callerLocal st 0).getD .v_bot

-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#A returning function can be Safe]]
/-- `get` on `[1, 2]` and `1` is safe and returns `2`: every run of its body is the certified one
(`exec_deterministic`), which returns with `2` in the return slot. -/
theorem get_in_safe :
    Safe getIn.table getIn.body getIn.start (fun o => ∃ st', o = .o_ret st' ∧ ret st' = .v_int .u32 (bitsN 32 2)) := by
  intro o h
  have := exec_deterministic h get_in_body
  subst this
  exact .inr ⟨⟨_, rfl, rfl⟩, fun _ h => by cases h⟩

-- @tg: verifies:: [[openspec:rs-semantics#Statement file#Numeric views agree with Rust on boundaries]]
-- The numeric views contracts read (Statement.lean), on `i32`/`u32` boundary patterns.
#guard (bitsN 32 (2 ^ 31)).toInt = -2147483648
#guard (bitsN 32 (2 ^ 32 - 1)).toInt = -1
#guard (bitsN 32 (2 ^ 31 - 1)).toInt = 2147483647
#guard (bitsN 32 (2 ^ 32 - 1)).toNat = 4294967295
#guard (bitsN 64 0).toInt = 0
#guard (Val.v_cons (u32 1) (.v_cons (u32 2) .v_nil)).len = 2
#guard match (Val.v_cons (u32 1) (.v_cons (u32 2) .v_nil)).nth 1 with
  | some (.v_int .u32 b) => b.toNat == 2
  | _ => false
#guard ((Val.v_cons (u32 1) .v_nil).nth 1).isNone
#guard (Num.s (.s .z)).toNat = 2

/-! `push2_holds` (R1b). -/

/-- The table of `push2`, the same in every `push2` image. -/
def push2.table : Fntable := Images.push2_panic.table

theorem vlist_inj {a b : List Val} (h : vlist a = vlist b) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y b =>
      simp only [vlist, Val.v_cons.injEq] at h
      rw [h.1, ih h.2]

/-- A `Vec<u32>`'s elements hold no loan. -/
theorem Dob.u32s {m : Mode} {ob : Obs} {ns : List Nat} (h : Dob m (vlist (ns.map u32)) ob) :
    ob = .ob_none := by
  induction ns generalizing ob with
  | nil => cases h; rfl
  | cons n ns ih =>
    cases h with
    | dob_cons hk hh =>
      cases hh
      cases hk with
      | dobk_none h' => exact ih h'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000 in
-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#push2 holds under its contract for every trace]]
/-- `push2` meets its specification under the test contract of `vec_push`, for every trace: an
empty trace or one whose head event is another call leaves the call unanswered (`co_env`); a
matching event is answered as the contract says, and the vector then ends with `2`. The proof
inverts the call with `inv_tac`, over a symbolic `Vec<u32>`. -/
theorem push2_holds : FnHolds vecPushExt push2.table (num 0) push2Spec := by
  intro args tr hpre htr c hc
  obtain ⟨ns, rfl⟩ := hpre
  simp only [argsOf, entryState, List.length, List.range, List.zip, List.map, vlist, Arg.value, Arg.lender, num, List.range.loop, List.zipWith] at hc
  simp only [push2.table, Images.push2_panic.table] at hc
  cases hc
  cases tr with
  | tr_nil =>
    inv_tac [Dob.u32s, Band.k1, Neq.eq1, Veq.eq1, Nne.irrefl, Kne.irrefl, Kout2.not_left,
      Kout2.not_right, Kout3.not_1, Kout3.not_2, Kout3.not_3, Kout4.not_1, Kout4.not_2, Kout4.not_3,
      Kout4.not_4]
    exact .inl rfl
  | tr_cons e tr =>
    cases e with
    | ev G Bs R Xs =>
    inv_tac [Dob.u32s, Band.k1, Neq.eq1, Veq.eq1, Nne.irrefl, Kne.irrefl, Kout2.not_left,
      Kout2.not_right, Kout3.not_1, Kout3.not_2, Kout3.not_3, Kout4.not_1, Kout4.not_2, Kout4.not_3,
      Kout4.not_4]
    inv_on Opqk
    · inv_on Band
      inv_tac [Dob.u32s, Band.k1, Neq.eq1, Veq.eq1, Nne.irrefl, Kne.irrefl, Kout2.not_left,
      Kout2.not_right, Kout3.not_1, Kout3.not_2, Kout3.not_3, Kout4.not_1, Kout4.not_2, Kout4.not_3,
      Kout4.not_4]
      obtain ⟨hp, -⟩ := htr
      obtain ⟨hR, hX⟩ := hp _ rfl trivial (ns.map u32) (u32 2) rfl
      subst hR; subst hX
      inv_tac [Dob.u32s, Band.k1, Neq.eq1, Veq.eq1, Nne.irrefl, Kne.irrefl, Kout2.not_left,
      Kout2.not_right, Kout3.not_1, Kout3.not_2, Kout3.not_3, Kout4.not_1, Kout4.not_2, Kout4.not_3,
      Kout4.not_4]
      refine .inr ⟨_, _, rfl, fun xs hxs => ?_⟩
      simp only [List.cons.injEq, Arg.mut.injEq, Val.v_array.injEq, and_true] at hxs
      rw [← vlist_inj hxs]
      rfl
    · inv_tac [Dob.u32s, Band.k1, Neq.eq1, Veq.eq1, Nne.irrefl, Kne.irrefl, Kout2.not_left,
      Kout2.not_right, Kout3.not_1, Kout3.not_2, Kout3.not_3, Kout4.not_1, Kout4.not_2, Kout4.not_3,
      Kout4.not_4]
      exact .inl rfl

/-! `exec?` on the image of `loop { break 3 }`: at statement level the break leaves the loop as
`o_break 2`; a function body that ends that way does not return, so the call is stuck. -/

/-- The table of `f() { loop { break 3 } }`, a function with one local. -/
def break3.table : Fntable := .ft_body .z (.s .z) (.s_loop (.s_break (num 3))) .ft_nil

/-- A caller with one local, the destination of the call. -/
def break3.caller : St := .st_mk (.fr_cons (.v_cons .v_bot .v_nil) .fr_nil) .z .tr_nil

-- @tg: verifies:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate#Unmatched break is a fault, not a missing derivation]]
theorem break3_call :
    exec? 10 break3.table (.s_call .z .ops_nil (.pl_local .z)) break3.caller = some (.o_fault .f_stuck) := by
  decide

theorem break3_call_exec :
    Exec break3.table (.s_call .z .ops_nil (.pl_local .z)) break3.caller (.o_fault .f_stuck) :=
  exec?_sound break3_call

/-! `exec?_loopfree_total` at work: the body `return`s after dropping its local, from a state whose
local holds a `bool`. -/

/-- The well-formedness side conditions of `exec?_loopfree_total` compute. -/
theorem drop_total (F : Fntable) : ∃ n o, exec? n F (.s_seq (.s_drop (.pl_local .z)) .s_return)
    (.st_mk (.fr_cons (.v_cons (.v_bool .k1) .v_nil) .fr_nil) .z .tr_nil) = some o :=
  ⟨_, exec?_loopfree_total ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
    (Nat.le_refl _)⟩

end LambdaHoare.Rust
