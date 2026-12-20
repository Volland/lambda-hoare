import Lake

open Lake DSL

-- @tg: implements:: [[openspec:lh-workspace#Rust sub-package skeleton]]
package «lambda-hoare-rust» where
  version := v!"0.0.1"
  testDriver := "RustTests"
  leanOptions := #[⟨`autoImplicit, false⟩]

require «lambda-hoare» from ".."

@[default_target] lean_lib LambdaHoareRust

/-- Spike S6 (M0). Not a default target. -/
lean_lib RustSpikes where
  srcDir := "spikes"
  roots := #[`S6.Llbc]

lean_lib RustTests where
  srcDir := "tests"
  roots := #[`Images, `RunTests, `Certified, `Semantics, `Axioms]
