import LHL
import Elpi

/-!
# λHoare

The root of the `LambdaHoare` library. LHL (`LHL.*`) is the semantics of record; everything in
this namespace is untrusted search and proof construction whose results the kernel checks.
-/

namespace LambdaHoare

/-- The LHL commit λHoare is pinned to. -/
def lhlRev : String := "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"

end LambdaHoare
