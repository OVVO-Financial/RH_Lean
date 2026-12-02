import Lake
open Lake DSL

package «RHLean» where
  version := v!"0.1.0"

-- Compiler, Mathlib and PNT+ match the Quasi-Riemann Tracker verifier pins.
-- PNT+ supplies the strong prime number theorem, the 1/log zero-free region
-- and the finite-height zero-free box that the strong-Mertens layer consumes.
require PrimeNumberTheoremAnd from git
  "https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git" @ "c39a751132c88b6e8080b74c74023fd95b3d8be0"

-- Mathlib comes last so its pin overrides the one PNT+ inherits transitively.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib RHLean

-- BEGIN PINNED NONTERMINAL ARITHMETIC SOURCE
lean_lib Lib where
  srcDir := "vendor/alpoge_forward_height"
  globs := #[.submodules `Lib]
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

lean_lib New where
  srcDir := "vendor/alpoge_forward_height"
  globs := #[.submodules `New]
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

lean_lib ForwardHeightSpine where
  srcDir := "vendor/alpoge_forward_height"
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

lean_lib ForwardHeightAudit where
  srcDir := "vendor/alpoge_forward_height"
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

lean_lib FixedTwistResidue where
  srcDir := "vendor/alpoge_forward_height"
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

lean_lib SourceForwardHeightConstruction where
  srcDir := "vendor/alpoge_forward_height"
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

lean_lib research where
  srcDir := "vendor/alpoge_forward_height"
  globs := #[.submodules `research]
  leanOptions := #[
    ⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, true⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]
  moreLeanArgs := #["--tstack=400000"]

-- END PINNED NONTERMINAL ARITHMETIC SOURCE
