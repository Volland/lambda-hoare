import LambdaHoareRust.Llbc

/-!
Helpers for writing values of the export in specs and tests (`bitsN`). Untrusted: a spec or theorem
that uses them states its meaning through them, so they stay small and structural.
-/

namespace LambdaHoare.Rust
open LambdaHoare.Rust.Llbc

/-- The value `n` as a `w`-bit little-endian bit string (least significant bit first). -/
def bitsN : Nat → Nat → Bits
  | 0, _ => .bnil
  | w + 1, n => .bc (if n % 2 = 1 then .k1 else .k0) (bitsN w (n / 2))

end LambdaHoare.Rust
