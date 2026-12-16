-- @tg: implements:: [[openspec:lh-workspace#Pinned workspace build]]
-- @tg: verifies:: [[openspec:lh-workspace#Pinned workspace build#Both libraries import in one file]]
import LHL
import Elpi

open Elpi.Cmd

/-- info: @LHL.Interp.not_holds_of_runRefutes : ∀ {s : LHL.Spec} {prog : LHL.Program} {proc : LHL.Proc} {σ₀ : LHL.State} {n : Nat}
  {hs : List Int} {bad : LHL.Exit → Bool},
  LHL.findProc prog.procs prog.main = some proc →
    LHL.IsEntryState prog σ₀ →
      s.pre σ₀ →
        (∀ (e : LHL.Exit), bad e = true → ¬s.post σ₀ e) →
          LHL.Interp.runRefutes (LHL.Interp.run n prog.table proc.body σ₀ hs) bad = true → ¬LHL.Holds s prog -/
#guard_msgs in
#check @LHL.Interp.not_holds_of_runRefutes

elpi_program s1
elpi_accumulate s1 lp%{ accumulate lean. }%

/-- info: T = {{LHL.Cmd}} -/
#guard_msgs in
#elpi s1 lp%{ lean.infer {{LHL.Cmd.skip}} T }%
