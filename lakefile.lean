import Lake

open Lake DSL

package «lambda-hoare» where
  version := v!"0.0.1"
  description := "λHoare: Hoare logic as λProlog clauses in Lean, over Meta's Leanified Hoare Logic."
  license := "Apache-2.0"
  testDriver := "Tests"
  leanOptions := #[⟨`autoImplicit, false⟩]

-- @tg: implements:: [[openspec:lh-workspace#Pinned workspace build]]
-- LHL is the semantics of record; pinned by commit, never vendored.
require LHL from git
  "https://github.com/facebookresearch/leanified-hoare-logic" @ "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"

-- lean-elpi: λProlog inside Lean; pinned by release tag.
require «lean-elpi» from git
  "https://github.com/Volland/lean-elpi" @ "v0.4.6"

@[default_target] lean_lib LambdaHoare

lean_lib Tests where
  srcDir := "tests"
  roots := #[`Axioms]

/-- Spike helpers (M0). Not a default target; `spikes/` is removed at M1 archive except the
reflection code M1 moves. -/
lean_lib Spikes where
  srcDir := "spikes"
  roots := #[`Common.Measure, `S1.Imports, `S2.Derive, `S2.RoundTrip, `S3.Refute, `S3.WpRfl, `S4.Unfold]
