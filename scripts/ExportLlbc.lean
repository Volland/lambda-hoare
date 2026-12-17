import Elpi

/-! Writes lean-elpi's raw export of the LLBC signature to `.lake/llbc-export.raw.lean`.
Run from the repository root by `scripts/export-llbc.py`; not part of any library. -/

open Elpi.LF in
#eval show IO Unit from do
  let src ← IO.FS.readFile "rust/elpi/lh_rs_sig.elpi"
  match loadSource "LambdaHoare.Rust.Llbc" "rust/elpi/lh_rs_sig.elpi" src with
  | .error e => throw (IO.userError e.toString)
  | .ok sig =>
    match exportSource sig with
    | .error e => throw (IO.userError e.toString)
    | .ok out => IO.FS.writeFile ".lake/llbc-export.raw.lean" out
