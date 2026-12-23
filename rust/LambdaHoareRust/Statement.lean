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

/-- The width of a bit string. -/
def Llbc.Bits.len : Bits → Nat
  | .bnil => 0
  | .bc _ bs => bs.len + 1

/-- The sum of a list value's integer elements, as numbers (`sum_slice`'s contract). -/
def Llbc.Val.sumNat : Val → Nat
  | .v_cons (.v_int _ b) vs => b.toNat + vs.sumNat
  | .v_cons _ vs => vs.sumNat
  | _ => 0

/-- The width of an integer type, in bits (`isize`/`usize`: 64, the pinned target). -/
def Llbc.Ity.width : Ity → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 | .isize | .usize => 64
  | .i128 | .u128 => 128

/-- The Rust types a generated precondition requires of the arguments
(decisions#Generated preconditions carry the argument types), as the translator reads them from
Charon's signature. `any`: a type the translator does not describe, no constraint. -/
inductive Ty where
  | any
  | int (t : Ity)
  | bool
  | unit
  /-- `[T]`: a list of `T` values (`v_array`). -/
  | slice (t : Ty)
  /-- A struct or enum: per variant, in order, its field types (`v_adt variant fields`). -/
  | adt (variants : List (List Ty))

mutual
/-- `v` is a value of type `t`: an integer of its type's width, a slice of values of the element
type with fewer than `2^63` elements (Rust: a slice's length is at most `isize::MAX`), an `adt`
value of one of the variants with fields of their types. -/
def Llbc.Val.HasTy : Val → Ty → Prop
  | _, .any => True
  | .v_int t b, .int t' => t = t' ∧ b.len = t'.width
  | .v_bool _, .bool => True
  | .v_adt .z .v_nil, .unit => True
  | .v_array es, .slice t => Llbc.Val.AllTy es t ∧ es.len < 2 ^ 63
  | .v_adt n fs, .adt vs => Llbc.Val.VariantTy fs n vs
  | _, _ => False
/-- Every element of a list value has type `t`. -/
def Llbc.Val.AllTy : Val → Ty → Prop
  | .v_nil, _ => True
  | .v_cons v vs, t => v.HasTy t ∧ Llbc.Val.AllTy vs t
  | _, _ => False
/-- The fields `fs` of variant `n` have the types `vs` lists for it. -/
def Llbc.Val.VariantTy : Val → Num → List (List Ty) → Prop
  | fs, .z, ts :: _ => Llbc.Val.FieldsTy fs ts
  | fs, .s n, _ :: vs => Llbc.Val.VariantTy fs n vs
  | _, _, [] => False
/-- A list value of fields with the types `ts`, one each. -/
def Llbc.Val.FieldsTy : Val → List Ty → Prop
  | .v_nil, [] => True
  | .v_cons v vs, t :: ts => v.HasTy t ∧ Llbc.Val.FieldsTy vs ts
  | _, _ => False
end

/-- How a parameter is passed, with the type of its value (`&T`, `&mut T`: the type behind). -/
inductive ArgTy where
  | val (t : Ty)
  | shr (t : Ty)
  | mut (t : Ty)

/-- The arguments have the parameters' types, one each. -/
def ArgsTy : List Arg → List ArgTy → Prop
  | [], [] => True
  | .val v :: as, .val t :: ts => v.HasTy t ∧ ArgsTy as ts
  | .shr v :: as, .shr t :: ts => v.HasTy t ∧ ArgsTy as ts
  | .mut v :: as, .mut t :: ts => v.HasTy t ∧ ArgsTy as ts
  | _, _ => False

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
