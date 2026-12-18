import LambdaHoareRust.Det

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

end LambdaHoare.Rust.Llbc
