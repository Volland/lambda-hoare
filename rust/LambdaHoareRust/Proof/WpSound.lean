import LambdaHoareRust.Proof.Wp
import LambdaHoareRust.Det

namespace LambdaHoare.Rust.Proof
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Det

/-!
# Soundness of `Wp` against the exported `Exec`

By the recursors of the export's `exec` block (`det_rec`), with a motive per family: an `exec`
derivation ends in an outcome every `Wp` derivation of its statement accepts; `seqk` and `loopk`
carry the intermediate assertion and the invariant; `swk`, `pick` and `pickk` the cases of a
switch. Calls by contract use `Valid`; calls through the relation need nothing.
-/

-- @tg: implements:: [[openspec:rs-proof#Soundness against the export]]
/-- The motives of the `exec` block; see the module docstring. -/
theorem sound_block (Γ : Contracts) :
    (∀ (F : Fntable) (s : Stmt) (S : St) (O : Outcome), Exec F s S O →
      Valid F Γ → ∀ Q, Wp F Γ s Q S → Good Q O) ∧
    (∀ (F : Fntable) (B : Stmt) (O1 O : Outcome), Seqk F B O1 O →
      Valid F Γ → ∀ (M : St → Prop) Q, Good (onOk M Q) O1 → (∀ τ, M τ → Wp F Γ B Q τ) → Good Q O) ∧
    (∀ (F : Fntable) (B : Stmt) (O1 O : Outcome), Loopk F B O1 O →
      Valid F Γ → ∀ (I : St → Prop) Q, Good (onLoop I Q) O1 → (∀ τ, I τ → Wp F Γ B (onLoop I Q) τ) →
        Good Q O) ∧
    (∀ (F : Fntable) (Cs : Stmt) (R : Res) (O : Outcome), Swk F Cs R O →
      Valid F Γ → ∀ Q, (∀ k, R ≠ .rs_flt k) → (∀ S' V, R = .rs_ok S' V → WpCases F Γ Cs V Q S') →
        Good Q O) ∧
    (∀ (F : Fntable) (Cs : Stmt) (V : Val) (S : St) (O : Outcome), Pick F Cs V S O →
      Valid F Γ → ∀ Q, WpCases F Γ Cs V Q S → Good Q O) ∧
    (∀ (F : Fntable) (K : Bit) (B Rest : Stmt) (V : Val) (S : St) (O : Outcome), Pickk F K B Rest V S O →
      Valid F Γ → ∀ Q, (K = .k1 → Wp F Γ B Q S) → (K = .k0 → WpCases F Γ Rest V Q S) → Good Q O) := by
  det_rec
  case exec_nop => intros; rename_i hw; cases hw; assumption
  case exec_seq =>
    intros; rename_i _hk _he ihk ihe hV Q hw
    cases hw with | seq M hA hB => exact ihk hV M Q (ihe hV _ hA) hB
  case exec_assign =>
    intros; rename_i hk he hV Q hw
    cases hw with | assign h => exact h _ he _ hk
  case exec_storage_live =>
    intros; rename_i hk hV Q hw
    cases hw with | live h => exact h _ hk
  case exec_storage_dead =>
    intros; rename_i hk hV Q hw
    cases hw with | dead h => exact h _ hk
  case exec_mention => intros; rename_i hw; cases hw; assumption
  case exec_drop =>
    intros; rename_i hk hV Q hw
    cases hw with | drop h => exact h _ hk
  case exec_assert =>
    intros; rename_i hk he hV Q hw
    cases hw with | assert h => exact h _ he _ hk
  case exec_switch =>
    intros; rename_i _hs he ihs hV Q hw
    cases hw with
    | switch hnf hc =>
      exact ihs hV Q (fun k h => hnf k (h ▸ he)) (fun S' V h => hc S' V (h ▸ he))
  case exec_switch_discr =>
    intros; rename_i _hs he ihs hV Q hw
    cases hw with
    | switchd hnf hc =>
      exact ihs hV Q (fun k h => hnf k (h ▸ he)) (fun S' V h => hc S' V (h ▸ he))
  case exec_case => intros; rename_i hw; cases hw
  case exec_default => intros; rename_i hw; cases hw
  case exec_nomatch => intros; rename_i hw; cases hw
  case exec_loop =>
    intros; rename_i _hl _he ihl ihe hV Q hw
    cases hw with | loop I hI hB => exact ihl hV I Q (ihe hV _ (hB _ hI)) hB
  case exec_break => intros; rename_i hw; cases hw; assumption
  case exec_continue => intros; rename_i hw; cases hw; assumption
  case exec_panic => intros; rename_i hw; cases hw
  case exec_return => intros; rename_i hw; cases hw; assumption
  case exec_ub => intros; rename_i hw; cases hw
  case exec_call =>
    intros; rename_i hk he _ihk hV Q hw
    cases hw with
    | call_rel h => exact h _ he _ hk
    | call c hΓ hnf hc =>
      cases hk with
      | callk_ok hcok hf =>
        obtain ⟨hpre, hpost⟩ := hc _ _ he
        exact hpost _ (hV _ c hΓ _ _ _ hpre hf) _ hcok
      | callk_flt => exact absurd he (hnf _)
  case seqk_ok =>
    intros; rename_i _he ihe hV M Q hg hB
    rcases hg with h | ⟨hM, _⟩
    · cases h
    · exact ihe hV Q (hB _ hM)
  case seqk_ret => intros; rename_i hg _; exact hg
  case seqk_break => intros; rename_i hg _; exact hg
  case seqk_continue => intros; rename_i hg _; exact hg
  case seqk_fault => intros; rename_i hg _; exact hg
  case seqk_env => intros; exact .inl rfl
  case exec_loop_end =>
    intros; rename_i _he ihe hV I Q hg hB
    rcases hg with h | ⟨hI, _⟩
    · cases h
    · exact ihe hV Q (.loop I hI hB)
  case exec_loop_continue =>
    intros; rename_i _he ihe hV I Q hg hB
    rcases hg with h | ⟨hI, _⟩
    · cases h
    · exact ihe hV Q (.loop I hI hB)
  case exec_loop_break =>
    intros; rename_i hg _
    rcases hg with h | ⟨hq, _⟩
    · cases h
    · exact .inr ⟨hq, fun _ h => by cases h⟩
  case exec_loop_break_out =>
    intros; rename_i hg _
    rcases hg with h | ⟨hq, _⟩
    · cases h
    · exact .inr ⟨hq, fun _ h => by cases h⟩
  case exec_loop_continue_out =>
    intros; rename_i hg _
    rcases hg with h | ⟨hq, _⟩
    · cases h
    · exact .inr ⟨hq, fun _ h => by cases h⟩
  case exec_loop_ret => intros; rename_i hg _; exact hg
  case exec_loop_fault => intros; rename_i hg _; exact hg
  case exec_loop_env => intros; exact .inl rfl
  case swk_ok =>
    intros; rename_i _hp ihp hV Q _hnf hc
    exact ihp hV Q (hc _ _ rfl)
  case swk_flt =>
    intros; rename_i hnf _
    exact absurd rfl (hnf _)
  case exec_switch_case =>
    intros; rename_i _hpk hv ihpk hV Q hw
    cases hw with | case h1 h0 => exact ihpk hV Q (h1 _ hv) (h0 _ hv)
  case exec_switch_fallback =>
    intros; rename_i _he ihe hV Q hw
    cases hw with | default hb => exact ihe hV Q hb
  case exec_switch_nomatch => intros; rename_i hw; cases hw
  case exec_switch_bad =>
    intros; rename_i hc hV Q hw
    cases hw <;> cases hc
  case exec_switch_hit =>
    intros; rename_i _he ihe hV Q h1 _
    exact ihe hV Q (h1 rfl)
  case exec_switch_miss =>
    intros; rename_i _hp ihp hV Q _ h0
    exact ihp hV Q (h0 rfl)
  all_goals (intros; trivial)

/-- `Wp` is sound: a statement with a `Wp` derivation is `Safe`. -/
theorem Wp.sound {F : Fntable} {Γ : Contracts} {s : Stmt} {Q : Outcome → Prop} {S : St}
    (hV : Valid F Γ) (hw : Wp F Γ s Q S) : Safe F s S Q :=
  fun o he => (sound_block Γ).1 F s S o he hV Q hw

/-- What a function body owes for `spec` on the arguments `as`: each result `retc` makes of its
outcome is the environment's failure or a return `spec.post` accepts. -/
def retQ (spec : Spec) (as : List Arg) (o : Outcome) : Prop :=
  ∀ c, Retc o c → c = .co_env ∨ ∃ st v, c = .co_ret st v ∧ spec.post as v (mutFinals as st)

/-- `g` of `F` has a body whose `Wp` derivations give `spec`, under `TraceOk ext` traces, with the
contracts `Γ` valid. -/
def FnProvable (ext : ExtContract) (F : Fntable) (g : Num) (spec : Spec) (Γ : Contracts) : Prop :=
  Valid F Γ ∧ ∃ N B, Lookup_fn F g (.fd_body N B) ∧
    ∀ as tr, spec.pre as → TraceOk ext tr → ∀ Fr K, Mkfr N (argsOf as) Fr K →
      K = .k1 ∧ ∀ Fs N' Tr, entryState as tr = .st_mk Fs N' Tr →
        Wp F Γ B (retQ spec as) (.st_mk (.fr_cons Fr Fs) N' Tr)

/-- A provable function meets its specification (`Statement.lean`'s `FnHolds`). -/
theorem fnProvable_holds {ext : ExtContract} {F : Fntable} {g : Num} {spec : Spec} {Γ : Contracts}
    (h : FnProvable ext F g spec Γ) : FnHolds ext F g spec := by
  obtain ⟨hV, N, B, hl, hb⟩ := h
  intro as tr hpre htr c hc
  cases hc with
  | fncall_def hf hl' =>
    cases Lookup_fn.det hl hl'
    cases hf with
    | fcall_body hbody hm =>
      obtain ⟨hk, hw⟩ := hb as tr hpre htr _ _ hm
      subst hk
      generalize hE : entryState as tr = E at hbody
      cases hbody with
      | fbody_ok hr he =>
        have hg := Wp.sound hV (hw _ _ _ hE) _ he
        rcases hg with h | ⟨hq, _⟩
        · subst h; cases hr; exact .inl rfl
        · exact hq _ hr

end LambdaHoare.Rust.Proof
