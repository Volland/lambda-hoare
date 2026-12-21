import LambdaHoareRust.Det
import LambdaHoareRust.ExecFn

/-!
Metatheory of the LLBC semantics (R1b). `exec_deterministic` follows from the uniqueness theorems
of every judgment reachable from `exec` (`Det.lean`). Untrusted: kernel-checked.
-/

namespace LambdaHoare.Rust.Llbc

-- @tg: implements:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]
/-- Two runs of a statement from one state reach the same outcome. -/
theorem exec_deterministic {F : Fntable} {s : Stmt} {st : St} {o₁ o₂ : Outcome}
    (h₁ : Exec F s st o₁) (h₂ : Exec F s st o₂) : o₁ = o₂ :=
  Exec.det h₁ h₂

-- @tg: implements:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]
/-- Run a statement: `Exec?` (`ExecFn.lean`), the generated interpreter that mirrors the clauses,
without its derivation. `none` when no clause applies within the fuel, which bounds the nesting of
statements, loop iterations and calls. -/
def exec? (fuel : Nat) (F : Fntable) (s : Stmt) (st : St) : Option Outcome :=
  (Exec? fuel F s st).map (·.1)

/-- What `exec?` returns is an outcome of the statement. -/
theorem exec?_sound {n : Nat} {F : Fntable} {s : Stmt} {st : St} {o : Outcome}
    (h : exec? n F s st = some o) : Exec F s st o := by
  unfold exec? at h
  cases e : Exec? n F s st with
  | none => simp [e] at h
  | some r =>
    simp [e] at h
    exact h ▸ r.2

end LambdaHoare.Rust.Llbc
