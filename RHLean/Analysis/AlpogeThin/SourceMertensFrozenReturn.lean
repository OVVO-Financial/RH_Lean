import SourceForwardHeightConstruction
import RHLean.Analysis.AlpogeThin.NativeForwardHeightCut
import research.MERTENS_CONVERSE_IDENTIFICATION
import RHLean.Analysis.SquareRootMatchedDegreeOneRecovery

/-!
Source-derived return to the original signed smooth-minus-transport endpoint.

The closed arithmetic forward producer excludes zeros to the right of one half.
Reflection and the existing Mertens converse turn that exclusion into a bound
on the actual Mobius sum. The existing signed recovery then identifies the
square endpoint with `A_R - T_R` and bounds its sum with the original frozen
high residual by `10 R`. Neither `A_R` nor `T_R` is bounded separately.

No terminal RH theorem supplies either conclusion. This is a return from the
source arithmetic, not an identification of physical Hasse rows with source
arithmetic rows. Stage this auxiliary module only in an environment containing
the actual source producer and the native Mertens-converse research closure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open private RHLean.Analysis.ForwardHeightReturn.principal_ne_zero from
  RHLean.Analysis.AlpogeThin.NativeForwardHeightCut

namespace RHLean.Analysis.SourceMertensFrozenReturn

open RHLean.Analysis.MertensExponent RHLean.Proof

/-- The existing actual Mertens half-growth statement, supplied by the closed
arithmetic forward construction and the proved analytic converse. -/
theorem mertensHalfGrowth : MertensGrowthAtMost (1 / 2 : ℝ) := by
  apply growthAtMost_of_strip (by norm_num : (0 : ℝ) ≤ 1 / 2)
  intro ρ hρ
  have hright : ρ.re ≤ (1 / 2 : ℝ) :=
    le_of_not_gt fun h ↦ RHLean.Analysis.ForwardHeightReturn.principal_ne_zero
      SourceForwardHeightConstruction.forwardHeightComparison ρ h hρ.1
  have href := nontrivialZero_one_sub hρ
  have hleft : (1 - ρ).re ≤ (1 / 2 : ℝ) :=
    le_of_not_gt fun h ↦ RHLean.Analysis.ForwardHeightReturn.principal_ne_zero
      SourceForwardHeightConstruction.forwardHeightComparison (1 - ρ) h href.1
  rw [Complex.sub_re, Complex.one_re] at hleft
  exact ⟨by linarith, hright⟩

/-- The original frozen/top/far signed residual has every positive exponent
loss at the original threshold. This closes the existing statement itself;
the source-derived Mertens bound stays on `A_R - T_R` before taking its norm. -/
theorem frozenTopFarResidualEpsilon :
    OrientedEpsilonBound.SquareRootFrozenTopFarResidualEpsilonBound := by
  intro ε hε
  obtain ⟨C, hC, hM⟩ := mertensHalfGrowth (ε / 2) (by linarith)
  refine ⟨C + 10, by linarith, ?_⟩
  intro R hR
  have hR1 : 1 ≤ R := by omega
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hRone : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hX : 1 ≤ squareRootEndpoint R := by
    unfold squareRootEndpoint
    have hsquare : 4 ≤ R ^ 2 := by nlinarith
    omega
  have hXle : (squareRootEndpoint R : ℝ) ≤ (R : ℝ) ^ 2 := by
    unfold squareRootEndpoint
    exact_mod_cast (Nat.sub_le (R ^ 2) 1)
  have hpower : ((R : ℝ) ^ 2) ^ ((1 : ℝ) / 2 + ε / 2) =
      (R : ℝ) ^ (1 + ε) := by
    calc
      _ = ((R : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2 + ε / 2) := by
        rw [Real.rpow_two]
      _ = (R : ℝ) ^ ((2 : ℝ) * ((1 : ℝ) / 2 + ε / 2)) :=
        (Real.rpow_mul hR0 _ _).symm
      _ = _ := by congr 1; ring
  have hendpoint : ‖mertensSummatory (squareRootEndpoint R)‖ ≤
      C * (R : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ C * (squareRootEndpoint R : ℝ) ^ ((1 : ℝ) / 2 + ε / 2) := hM _ hX
      _ ≤ C * ((R : ℝ) ^ 2) ^ ((1 : ℝ) / 2 + ε / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hXle (by linarith)) hC
      _ = _ := by rw [hpower]
  have hroot : (R : ℝ) ≤ (R : ℝ) ^ (1 + ε) := by
    calc
      (R : ℝ) = (R : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hRone (by linarith)
  have hclock : squarePrefixMertens (R - 1) =
      mertensSummatory (squareRootEndpoint R) := by
    unfold squarePrefixMertens squarePrefixEndpoint squareRootEndpoint
    rw [Nat.sub_add_cancel hR1]
  have hboundary :=
    norm_squareRootRecoveredMatchedTransport_add_frozenTopFar_le_ten_root R hR
  rw [squareRootMatched_sub_positivePrimeTransform_eq_squarePrefixMertens R hR1,
    hclock] at hboundary
  calc
    ‖lowWheelFrozenTopFarResidual R‖ =
        ‖(mertensSummatory (squareRootEndpoint R) + lowWheelFrozenTopFarResidual R) -
          mertensSummatory (squareRootEndpoint R)‖ := by congr 1; ring
    _ ≤ ‖mertensSummatory (squareRootEndpoint R) + lowWheelFrozenTopFarResidual R‖ +
        ‖mertensSummatory (squareRootEndpoint R)‖ := norm_sub_le _ _
    _ ≤ 10 * (R : ℝ) + C * (R : ℝ) ^ (1 + ε) :=
      add_le_add hboundary hendpoint
    _ ≤ 10 * (R : ℝ) ^ (1 + ε) + C * (R : ℝ) ^ (1 + ε) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 10))
        (le_refl (C * (R : ℝ) ^ (1 + ε)))
    _ = (C + 10) * (R : ℝ) ^ (1 + ε) := by ring

end RHLean.Analysis.SourceMertensFrozenReturn

#print axioms RHLean.Analysis.SourceMertensFrozenReturn.mertensHalfGrowth
#print axioms RHLean.Analysis.SourceMertensFrozenReturn.frozenTopFarResidualEpsilon

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let forward := `SourceForwardHeightConstruction.forwardHeightComparison
  let mertens := `RHLean.Analysis.SourceMertensFrozenReturn.mertensHalfGrowth
  let mertensType ← liftTermElabM do
    let t ← Term.elabType (← `(RHLean.Analysis.MertensExponent.MertensGrowthAtMost
      (1 / 2 : ℝ)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  let forbidden := [`Data.heightLe_volume_rows, `Data.integral_forms_long,
    `New.grh, `riemannHypothesis, `native_riemannHypothesis,
    `riemannHypothesis_of_forwardHeightComparison, `nonvanishing_of_forward,
    `zeta_zeros_on_line_from_nonvanishing, `lFunction_ne_zero_at_of_forward,
    `RHLean.Analysis.SourceForwardHeightReturn.riemannHypothesis,
    `RHLean.Analysis.ForwardHeightReturn.riemannHypothesis_of_forwardHeightComparison,
    `RHLean.Analysis.AlpogeNativeBoundHandoff.riemannHypothesis_of_smallEpsilonWindowBound,
    `RHLean.Analysis.UniversalEnvelope.criticalZeros_of_riemannHypothesis,
    `RHLean.Analysis.UniversalEnvelope.mertens_half_iff_riemannHypothesis,
    `RHLean.Analysis.riemannHypothesis_of_mertensEnergy,
    `RHLean.Proof.riemannHypothesis_of_recoveredMatchedTransportBounded,
    `RHLean.Proof.riemannHypothesis_of_frozenTopFarResidualEpsilon_via_recovered,
    `RHLean.Proof.OrientedEpsilonBound.riemannHypothesis_of_frozenTopFarResidualEpsilon]
  for (root, expected, required) in [
      (mertens, mertensType,
        [`RHLean.Analysis.MertensExponent.growthAtMost_of_strip,
         `RHLean.Analysis.MertensExponent.nontrivialZero_one_sub,
         `eventually_primeError_le_rpow_of_forward,
         `RHLean.Analysis.ForwardHeightReturn.exists_fixed_twist_detecting_native_zero]),
      (`RHLean.Analysis.SourceMertensFrozenReturn.frozenTopFarResidualEpsilon,
        mkConst `RHLean.Proof.OrientedEpsilonBound.SquareRootFrozenTopFarResidualEpsilonBound,
        [mertens,
         `RHLean.Proof.squareRootMatched_sub_positivePrimeTransform_eq_squarePrefixMertens,
         `RHLean.Proof.norm_squareRootRecoveredMatchedTransport_add_frozenTopFar_le_ten_root])] do
    let some (.thmInfo thm) := env.checked.get.find? root |
      throwError "Missing closed Mertens/frozen theorem: {root}"
    unless thm.levelParams.isEmpty do
      throwError "Unexpected Mertens/frozen universe parameters: {root}"
    unless thm.type == expected do
      throwError "Changed original Mertens/frozen quantifiers or target: {root}"
    if thm.type.isForall then throwError "Unexpected remaining Mertens/frozen premise: {root}"
    let count ← ForwardCutAudit.recordClosure env root (forward :: required) forbidden
      (root.toString ++ ".closure.txt")
    let .ok names := ForwardCutAudit.closure env [root] |
      throwError "Incomplete Mertens/frozen dependency closure: {root}"
    for n in names.toArray do
      let s := n.toString.toLower.replace "_" ""
      if s.contains "anygeometry" || s.contains "geocl" then
        throwError "Forbidden geometric placeholder supplier: {n}"
    logInfo m!"SOURCE_MERTENS_FROZEN_CLOSURE {root} {count}"
  logInfo "SOURCE_MERTENS_FROZEN_RETURN_CHECKED"
