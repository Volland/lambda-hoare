import LambdaHoareRust.Translate
import LambdaHoareRust.Run

/-!
`lh-rs`: the compiled entry points behind `cargo lh` and the conformance runner.

- `lh-rs translate ELPI_DIR INPUT [FN…]`: R2's translator (`LambdaHoareRust/Translate.lean`).
- `lh-rs spec ELPI_DIR INPUT FN…`: R2's contract translator (`rust/elpi/lh_rs_spec.elpi`).
- `lh-rs batch IN OUT`: R1's interpreter over a batch of `fncall` goals (`Run.batch`).
-/

def main (args : List String) : IO UInt32 := do
  match args with
  | "translate" :: dir :: input :: fns => LambdaHoare.Rust.Translate.main dir input fns
  | "spec" :: dir :: input :: fns => LambdaHoare.Rust.Translate.specMain dir input fns
  | ["batch", inp, out] => LambdaHoare.Rust.Run.batch (input := inp) (output := out); return 0
  | _ =>
    IO.eprintln "usage: lh-rs translate ELPI_DIR INPUT [FN…] | lh-rs batch IN OUT"
    return 2
