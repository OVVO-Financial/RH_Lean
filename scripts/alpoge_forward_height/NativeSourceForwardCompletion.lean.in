import SourceForwardHeightConstruction
import RHLean.Analysis.AlpogeThin.NativeForwardHeightCut

/-!
Native entry point for the already constructed nonterminal arithmetic supplier.

Stage this file as
`RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion`. The source-derived
forward comparison supplies the literal complete native windows. The terminal
declaration consumes the closed existential window witness through the unchanged
#1205 handoff, so the existing production audit can independently locate and
replay that application.

This file does not import `SourceForwardHeightReturn` or an external terminal
RH/GRH theorem. It does not identify the physical Hasse family with the source
arithmetic rows, change the production acceptance contract, or assert that its
independent mathematical-review and toolchain requirements have been met.
Hosted verification and its exact scope are recorded in the source receipt.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open RHLean.Analysis.AlpogeNativeBoundHandoff

namespace RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion

/-- A closed witness with the exact original arithmetic and complete-window
quantifiers. The constants are fixed before the exponent and window location.
Its proof uses the nonterminal arithmetic forward producer directly. -/
theorem completeWindow :
    ∃ K ε₁ : ℝ, 0 < K ∧ 0 < ε₁ ∧ SmallEpsilonWindowBound K ε₁ :=
  ⟨1, 1 / 4, by norm_num, by norm_num,
    ForwardHeightReturn.smallEpsilonWindow_of_forward
      SourceForwardHeightConstruction.forwardHeightComparison⟩

end RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion

/-- The literal native terminal proposition, obtained from the independently
constructed complete-window witness through the original #1205 consumer.
The arithmetic provenance is source-derived; no physical reconstruction is
asserted by this declaration. -/
theorem native_riemannHypothesis : RiemannHypothesis := by
  obtain ⟨K, ε₁, _, hε₁, bound⟩ :=
    RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion.completeWindow
  exact riemannHypothesis_of_smallEpsilonWindowBound hε₁ bound

#print axioms RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion.completeWindow
#print axioms native_riemannHypothesis

namespace NativeSourceForwardCompletionAudit

open Lean Elab Command Meta

/-- The original positive-window form accepted by `NativeRHCompletion`.
This is an audit formula, not an assumed input to either proof. -/
private def OriginalWindowClaim : Prop :=
  ∃ K ε₁ : ℝ, 0 < K ∧ 0 < ε₁ ∧ SmallEpsilonWindowBound K ε₁

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let forward := `SourceForwardHeightConstruction.forwardHeightComparison
  let windows :=
    `RHLean.Analysis.AlpogeThin.NativeSourceForwardCompletion.completeWindow
  let root := `native_riemannHypothesis
  let handoff :=
    `RHLean.Analysis.AlpogeNativeBoundHandoff.riemannHypothesis_of_smallEpsilonWindowBound
  let forbidden := [`Data.heightLe_volume_rows, `Data.integral_forms_long,
    `New.grh, `riemannHypothesis, `riemannHypothesis_of_forwardHeightComparison,
    `nonvanishing_of_forward, `zeta_zeros_on_line_from_nonvanishing,
    `lFunction_ne_zero_at_of_forward,
    `RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis]
  for n in forbidden do
    if (env.find? n).isSome then
      throwError "Forbidden imported terminal or original forward result: {n}"
  for (r, required, excluded) in [
      (windows, [forward,
        `RHLean.Analysis.ForwardHeightReturn.smallEpsilonWindow_of_forward,
        `Data.crude_rows, `one_determinant,
        `Data.heightLe_inv_ratio, `Data.integral_forms_long_of_forward,
        `RHLean.Analysis.AlpogeThin.principalGz_abs_le_of_zero_exclusion,
        `RHLean.Analysis.AlpogeThin.explicitFormula_closed,
        `RHLean.Analysis.AlpogeThin.zerosWindow_closed],
        root :: handoff ::
          `RHLean.Analysis.ForwardHeightReturn.riemannHypothesis_of_forwardHeightComparison ::
          forbidden),
      (root, [windows, forward, handoff], forbidden)] do
    let some (.thmInfo thm) := env.checked.get.find? r |
      throwError "Missing closed native theorem: {r}"
    unless thm.levelParams.isEmpty && !thm.type.isForall do
      throwError "Unexpected native theorem premises or universes: {r}"
    if r == root && thm.type != mkConst `RiemannHypothesis then
      throwError "Wrong native terminal proposition: {thm.type}"
    if r == windows then
      unless ← liftTermElabM <| withNewMCtxDepth <|
          isDefEq thm.type (mkConst ``OriginalWindowClaim) do
        throwError "Changed original existential window quantifiers: {thm.type}"
    let count ← ForwardCutAudit.recordClosure env r required excluded
      (r.toString ++ ".closure.txt")
    let .ok names := ForwardCutAudit.closure env [r] |
      throwError "Incomplete native source-derived dependency closure: {r}"
    for n in names.toArray do
      let s := n.toString.toLower.replace "_" ""
      if s.contains "anygeometry" || s.contains "geocl" then
        throwError "Forbidden geometric placeholder supplier: {n}"
    logInfo m!"NATIVE_SOURCE_FORWARD_COMPLETION_CLOSURE {r} {count}"
  logInfo "NATIVE_SOURCE_FORWARD_COMPLETION_CHECKED: source-derived native entry point; physical reconstruction and production acceptance not asserted"

end NativeSourceForwardCompletionAudit
