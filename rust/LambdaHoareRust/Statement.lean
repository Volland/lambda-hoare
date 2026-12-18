import LambdaHoareRust.Llbc

/-!
TRUSTED (constraints#Rust semantics is the exported signature): what a Track B theorem says, over
the exported semantics `Llbc.lean`. Hand-written because these quantify over all outcomes, which
an LF judgment cannot (decisions#A hand-written statement file joins the trust base). Reviewed
with every change.
-/

-- @tg: implements:: [[openspec:rs-semantics#Statement file]]
namespace LambdaHoare.Rust
open LambdaHoare.Rust.Llbc

/-- A unary numeral of the signature. -/
def num : Nat → Num
  | 0 => .z
  | n + 1 => .s (num n)

/-- A Lean list as a list value (`v_nil`, `v_cons`). -/
def vlist : List Val → Val
  | [] => .v_nil
  | v :: vs => .v_cons v (vlist vs)

/-- A unary numeral as a number. -/
def Llbc.Num.toNat : Num → Nat
  | .z => 0
  | .s n => n.toNat + 1

/-- Little-endian bits (least significant first) as an unsigned number. -/
def Llbc.Bits.toNat : Bits → Nat
  | .bnil => 0
  | .bc .k0 bs => 2 * bs.toNat
  | .bc .k1 bs => 2 * bs.toNat + 1

/-- Bits as a two's-complement integer: the top bit weighs `-2^(w-1)`. -/
def Llbc.Bits.toInt : Bits → Int
  | .bnil => 0
  | .bc .k0 .bnil => 0
  | .bc .k1 .bnil => -1
  | .bc .k0 bs => 2 * bs.toInt
  | .bc .k1 bs => 2 * bs.toInt + 1

/-- The length of a list value (`v_cons` cells). -/
def Llbc.Val.len : Val → Nat
  | .v_cons _ vs => vs.len + 1
  | _ => 0

/-- Element `i` of a list value. -/
def Llbc.Val.nth : Val → Nat → Option Val
  | .v_cons v _, 0 => some v
  | .v_cons _ vs, i + 1 => vs.nth i
  | _, _ => none

/-- An assumed contract of a function without a body (a `std` function, or a dependency that uses
`unsafe`): over its arguments, then its answer and the new values behind its `&mut` arguments.
A hypothesis of the theorems that use it, never an axiom. -/
structure Contract where
  pre : Val → Prop
  post : Val → Ret → Val → Prop

/-- The assumed contracts, by function number; `none` for a function with no contract. -/
abbrev ExtContract := Num → Option Contract

-- @tg: implements:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds]]
/-- Every answer of the trace to a contracted function whose precondition holds meets the
postcondition. Answers to calls outside `pre`, or to functions without a contract, are free: a
trace may answer them with a panic. -/
def TraceOk (ext : ExtContract) : Trace → Prop
  | .tr_nil => True
  | .tr_cons (.ev g args r outs) rest =>
      (∀ c, ext g = some c → c.pre args → c.post args r outs) ∧ TraceOk ext rest

/-- A statement is safe from a state: every outcome is either an unanswered opaque call (`o_env`,
the environment's failure) or no fault and accepted by `Q`. Returns, loop exits and normal
completion are all judged by `Q`. -/
def Safe (F : Fntable) (s : Stmt) (st : St) (Q : Outcome → Prop) : Prop :=
  ∀ o, Exec F s st o → o = .o_env ∨ (Q o ∧ ∀ f, o ≠ .o_fault f)

/-- How a caller passes an argument: by value, as `&mut` to a value it lends, or as `&` to it. -/
inductive Arg where
  | val (v : Val)
  | mut (v : Val)
  | shr (v : Val)

/-- The argument value for argument `i`: a borrow of loan `i` for the reference kinds. -/
def Arg.value (i : Nat) : Arg → Val
  | .val v => v
  | .mut v => .v_mborrow (num i) v
  | .shr _ => .v_sborrow (num i) .rp_nil

/-- The caller's local `i + 1` before the call: the lender of argument `i`. -/
def Arg.lender (i : Nat) : Arg → Val
  | .val _ => .v_bot
  | .mut _ => .v_mloan (num i)
  | .shr v => .v_sloan (.ns_cons (num i) .ns_nil) v

/-- The argument list value of a call. -/
def argsOf (as : List Arg) : Val :=
  vlist ((List.range as.length).zip as |>.map fun (i, a) => a.value i)

/-- The entry state of a call: one caller frame holding a lender per argument (local 0 unused),
loans numbered from 0 by argument position, and the trace. -/
def entryState (as : List Arg) (tr : Trace) : St :=
  .st_mk (.fr_cons (vlist (.v_bot :: ((List.range as.length).zip as |>.map fun (i, a) =>
    a.lender i))) .fr_nil) (num as.length) tr

/-- The caller's local `n`, in the innermost frame of a state. -/
def callerLocal (st : St) (n : Nat) : Option Val :=
  match st with
  | .st_mk (.fr_cons fr _) _ _ => nth fr n
  | _ => none
where
  nth : Val → Nat → Option Val
    | .v_cons v _, 0 => some v
    | .v_cons _ vs, k + 1 => nth vs k
    | _, _ => none

/-- After the call, the values behind the `&mut` arguments, in argument order. -/
def mutFinals (as : List Arg) (st : St) : List (Option Val) :=
  (List.range as.length).zip as |>.filterMap fun (i, a) =>
    match a with
    | .mut _ => some (callerLocal st (i + 1))
    | _ => none

/-- A function's specification: over its arguments, then its result and the final values behind
its `&mut` arguments. -/
structure Spec where
  pre : List Arg → Prop
  post : List Arg → Val → List (Option Val) → Prop

/-- Function `g` of table `F` meets `spec` under the assumed contracts `ext`: for every trace whose
answers respect `ext` and every argument list `spec.pre` admits, every call result is either an
unanswered opaque call or a return (no fault, no panic) whose result meets `spec.post`. -/
def FnHolds (ext : ExtContract) (F : Fntable) (g : Num) (spec : Spec) : Prop :=
  ∀ (as : List Arg) (tr : Trace), spec.pre as → TraceOk ext tr →
    ∀ c, Fncall F g (argsOf as) (entryState as tr) c →
      c = .co_env ∨ ∃ st v, c = .co_ret st v ∧ spec.post as v (mutFinals as st)

end LambdaHoare.Rust
