import Lake

open Lake DSL

-- @tg: implements:: [[openspec:lh-workspace#Rust sub-package skeleton]]
package «lambda-hoare-rust» where
  version := v!"0.0.1"
  testDriver := "RustTests"
  leanOptions := #[⟨`autoImplicit, false⟩]

require «lambda-hoare» from ".."

@[default_target] lean_lib LambdaHoareRust

/-- `lh-rs translate …` (R2's translator) and `lh-rs batch …` (R1's interpreter, compiled). -/
lean_exe «lh-rs» where
  root := `LambdaHoareRust.Main

/-- R2's generated images and contracts (`cargo lh translate`, committed under `rust/out/`). -/
lean_lib RustOut where
  srcDir := "out"
  globs := #[.submodules `s5_conformance, .submodules `adler32, .submodules `adler2,
    .submodules `r4_fixtures]

/-- R3's certificates: loop invariants and callee contracts for `lh_rs_wp`, under `rust/certs/`. -/
lean_lib RustCerts where
  srcDir := "certs"
  roots := #[`sum_slice, `max_index]

/-- R4's case studies: published crates, proved function by function. -/
lean_lib RustCaseStudies where
  srcDir := "case-studies"
  roots := #[`Adler32, `Adler2]

/-- Spike S6 (M0). Not a default target. -/
lean_lib RustSpikes where
  srcDir := "spikes"
  roots := #[`S6.Llbc]

lean_lib RustTests where
  srcDir := "tests"
  roots := #[`Images, `RunTests, `Certified, `Semantics, `Axioms, `Translate.Clauses, `Translate.Specs, `Proof.Examples, `Proof.Loops, `Proof.Facts, `Proof.Errors, `Proof.Report,
    `StdLib.Contracts, `StdLib.Shared, `StdLib.Events, `NoAxioms]
