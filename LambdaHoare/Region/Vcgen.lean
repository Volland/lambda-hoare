import LHL.Vcgen.Vcgen

/-!
# Region lemmas for `lh_vcgen`

The three lemmas `lh_vcgen`'s proof skeleton (`elpi/lh_vcgen.elpi`) and its residual
normalization (`LambdaHoare/Vcgen.lean` `closeVc`) use.  `lh_export` copies the text between the
`@region` markers into every exported VCGen region, so it imports only `LHL.Vcgen.Vcgen`, inside
the vcgen arm's scope.
-/

namespace LambdaHoare.Region

-- @region begin
/-- `OkThen r k` from `r = .ok v` and `k v`. -/
theorem lh_okThen_of {α : Type} {r : Except LHL.Fault α} {k : α → Prop} {v : α} (h : r = .ok v)
    (p : k v) : LHL.Vcgen.OkThen r k := by
  subst h; exact p

/-- An evaluation fact as `OkThen`, the form LHL's `vc_gen` rewrites. -/
theorem lh_eq_ok_of_okThen {α : Type} {r : Except LHL.Fault α} {v : α}
    (h : LHL.Vcgen.OkThen r fun w => w = v) : r = .ok v := by
  cases r with
  | ok w => exact congrArg Except.ok h
  | error _ => exact h.elim

/-- `retThen e k` through a `returning` contract's postcondition: `e` returned some `v` (else
    the postcondition is `False`), and `k v`. -/
theorem lh_retThen_returning {pre : LHL.InitialState → Prop}
    {post : LHL.InitialState → Int → LHL.GlobalState → Prop} {i : LHL.InitialState}
    {e : LHL.Exit} {k : Int → Prop} (h : (LHL.Contract.returning pre post).post i e)
    (hk : ∀ v (σ : LHL.State), e = .ret (some v) σ → post i v σ.glob → k v) :
    LHL.Vcgen.retThen e k := by
  cases e with
  | ok σ => exact h.elim
  | ret mv σ =>
    cases mv with
    | none => exact h.elim
    | some v => exact hk v σ rfl h
-- @region end

end LambdaHoare.Region
