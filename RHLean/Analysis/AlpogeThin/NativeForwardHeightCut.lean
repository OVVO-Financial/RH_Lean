import ForwardHeightSpine
import ForwardHeightAudit
import FixedTwistResidue
import RHLean.Analysis.AlpogeNativeBoundConsequences
import RHLean.Analysis.AlpogeThin.NativeExistingRecoveryPayment
import RHLean.Analysis.AlpogeThin.NativePrincipalSpectralReturn

set_option autoImplicit false
set_option relaxedAutoImplicit false

open RHLean.Analysis RHLean.Analysis.AlpogeNativeBoundHandoff

namespace RHLean.Analysis.ForwardHeightReturn

open Complex DirichletCharacter Finset Filter Topology

private theorem principal_ne_zero (forward : ForwardHeightComparison) (ρ : ℂ)
    (hs : 1 / 2 < ρ.re) : riemannZeta ρ ≠ 0 := by
  classical
  intro hz
  let ε := (min ρ.re 1 - 1 / 2) / 51
  let β := 8 * ε + 2⁻¹
  have εpos : 0 < ε := by dsimp [ε]; linarith [lt_min hs (by norm_num : (1:ℝ)/2 < 1)]
  have εsmall : ε < 1 / 100 := by dsimp [ε]; linarith [min_le_right ρ.re 1]
  have hβ : 1 / 2 < β := by dsimp [β]; linarith
  have near : β < ρ.re := by dsimp [β, ε]; linarith [min_le_left ρ.re 1]
  let a : ZMod 18480 := 9239
  have ha : IsUnit a := IsUnit.of_mul_eq_one a (by rfl)
  have H (d : Nat.Primes) (e : (d.val : ZMod 18480) = a) :
      (d.val % 8 = 7 ∧ Nat.Coprime 18480 d.val) ∧
      ∀ᶠ x in atTop, primeError d 18480 x ≤ x ^ (β - 1) := by
    let P : Parameters := ⟨18480, d, dvd_refl _, d.2, fixed_modulus_congruence d e⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
      eventually_primeError_le_rpow_of_forward forward P ⟨by linarith, εsmall⟩⟩
  obtain ⟨d, e, detect⟩ := exists_fixed_twist_detecting_native_zero 18480 hβ near hz ha
    (fun d e ↦ (H d e).1)
  exact detect (H d e).2

/-- The actual inclusive native Chebyshev error at the von-Koch
square-root times log-squared scale. The source arithmetic excludes the
off-line zeros directly; no terminal RH theorem supplies this estimate. -/
theorem nativePNTError_vonKoch_of_forward (forward : ForwardHeightComparison) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 2 ≤ N →
      |nativePNTError N| ≤
        A * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨A, hA, bound⟩ :=
    AlpogeThin.principalPsi_bound_of_zero_exclusion (principal_ne_zero forward)
  refine ⟨A, hA, fun N hN ↦ ?_⟩
  have h := bound (N : ℝ) (by exact_mod_cast hN)
  rw [AlpogeThin.principalPsi_natCast_eq_nativePNTError,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [Real.sqrt_eq_rpow, mul_assoc] using h

/-- The same real source at every location in every requested window. -/
theorem smallEpsilonWindow_of_forward (forward : ForwardHeightComparison) :
    SmallEpsilonWindowBound 1 (1 / 4) := by
  intro ε hε hsmall
  obtain ⟨C, _, hC⟩ :=
    AlpogeThin.principalGz_abs_le_of_zero_exclusion (principal_ne_zero forward) hε hsmall
  refine ⟨C, fun Y₀ ↦ ⟨max Y₀ 2, le_max_left _ _, fun y hy ↦ ?_⟩⟩
  simpa only [one_mul] using (le_abs_self _).trans (hC y ((le_max_right _ _).trans hy.1))

theorem riemannHypothesis_of_forwardHeightComparison (forward : ForwardHeightComparison) :
    RiemannHypothesis :=
  riemannHypothesis_of_smallEpsilonWindowBound (by norm_num) (smallEpsilonWindow_of_forward forward)

/-- Read the same real estimate on the principal cyclic section and at each signed
integer endpoint. Both readings use the constant from the spectral integral. -/
theorem principalCyclic_and_NNS_of_forward (forward : ForwardHeightComparison)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, 2 ≤ x →
        |(AlpogeThin.Formalism.HC.Level.cyc AlpogeThin.Formalism.HC.PChar.one).Gm x| ≤
          C * x ^ (1 / 2 + ε)) ∧
      ∀ N : ℕ, 2 ≤ N →
        |(N : ℝ) * nativeAlpogeCenteredHistory N| ≤ C * (N : ℝ) ^ (1 / 2 + ε) ∧
        alpogeGzNNSUpper N ≤ alpogeGzNNSLower N + Real.log N - (harmonic N : ℝ) -
          Real.eulerMascheroniConstant + C * (N : ℝ) ^ (-1 / 2 + ε) := by
  obtain ⟨C, hC, bound⟩ :=
    AlpogeThin.principalGz_abs_le_of_zero_exclusion (principal_ne_zero forward) hε hsmall
  refine ⟨C, hC, fun x hx ↦ ?_, fun N hN ↦ ?_⟩
  · rw [AlpogeThin.nativePrincipalCyclicGm_eq_statementOCGz]
    exact bound x hx
  · have habs := bound (N : ℝ) (by exact_mod_cast hN)
    rw [statementOCGz_natCast] at habs
    have hN1 : 1 ≤ N := by omega
    refine ⟨?_, (nativeAlpogeGz_rpow_le_iff_NNSUpper N hN1 C ε).1 ((le_abs_self _).trans habs)⟩
    rwa [nativeAlpogeGz_eq_NNSHistory N hN1, alpogeGzNNSHistory_eq_nativeCenteredHistory] at habs

/-- The same critical exponent on every physically prime-complete candidate family. -/
theorem candidateRemoval_of_forward (forward : ForwardHeightComparison)
    (candidates : ℕ → Finset ℕ) (hsub : ∀ N, candidates N ⊆ Finset.Icc 1 N)
    (hprime : ∀ N p, p ∈ Finset.Icc 1 N → p.Prime → p ∈ candidates N) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      nativeSquareCandidateCapacity (candidates N) N - C * (N : ℝ) ^ (1 / 2 + η) ≤
        nativeSquareCompositeRemoval (candidates N) N := by
  apply (nativeAlpogeGz_eventual_rpow_iff_candidateRemoval candidates hsub hprime).1
  intro η hη
  let ε := min η (1 / 8 : ℝ)
  have hε : 0 < ε := lt_min hη (by norm_num)
  have hsmall : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, hC, bound⟩ :=
    AlpogeThin.principalGz_abs_le_of_zero_exclusion (principal_ne_zero forward) hε hsmall
  refine ⟨C, hC, 2, fun N hN hN1 ↦ ?_⟩
  have h := (le_abs_self _).trans (bound (N : ℝ) (by exact_mod_cast hN))
  rw [statementOCGz_natCast] at h
  have hexp : 1 / 2 + ε ≤ 1 / 2 + η :=
    add_le_add (le_refl (1 / 2 : ℝ)) (min_le_left η (1 / 8 : ℝ))
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hexp) hC)

end RHLean.Analysis.ForwardHeightReturn

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [`Data.heightLe_volume_rows, `Data.integral_forms_long, `New.grh, `riemannHypothesis,
      `riemannHypothesis_of_forwardHeightComparison, `nonvanishing_of_forward,
      `zeta_zeros_on_line_from_nonvanishing, `lFunction_ne_zero_at_of_forward] do
    if (env.find? n).isSome then throwError "Forbidden imported endpoint or forward result: {n}"
  let root := `RHLean.Analysis.ForwardHeightReturn.riemannHypothesis_of_forwardHeightComparison
  let windows := `RHLean.Analysis.ForwardHeightReturn.smallEpsilonWindow_of_forward
  for (r, required) in [(root, [windows,
      `RHLean.Analysis.AlpogeNativeBoundHandoff.riemannHypothesis_of_smallEpsilonWindowBound]),
      (windows, [`RHLean.Analysis.AlpogeThin.explicitFormula_closed,
        `RHLean.Analysis.AlpogeThin.zerosWindow_closed, `RHLean.Analysis.AlpogeThin.QH.g_integral,
        `RHLean.Analysis.AlpogeThin.Formalism.HermitianLattices.GL2a2.psi_zero_integral_constant,
        `Data.integral_forms_long_of_forward, `Data.heightLe_inv_ratio,
        `RHLean.Analysis.alpogeNativeGzTransform_at_zero,
        `RHLean.Analysis.AlpogeThin.principal_level_preserves_zeta_order,
        `exists_entireL_quadTwist_ne_zero, `isPolar_primeError, `IsPolar.landau])] do
    let some (.thmInfo thm) := env.checked.get.find? r | throwError "Missing theorem: {r}"
    let .forallE _ dom body _ := thm.type | throwError "Expected a single argument: {r}"
    unless dom == mkConst `ForwardHeightComparison && !body.isForall do
      throwError "Unexpected premise: {r}"
    if r == root && body != mkConst `RiemannHypothesis then
      throwError "Unexpected terminal type: {body}"
    if r == windows && !body.getAppFn.isConstOf `RHLean.Analysis.AlpogeNativeBoundHandoff.SmallEpsilonWindowBound then
      throwError "Unexpected window proposition: {body}"
    let count ← ForwardCutAudit.recordClosure env r required [`Data.heightLe_volume_rows, `New.grh, `riemannHypothesis,
        `riemannHypothesis_of_forwardHeightComparison, `nonvanishing_of_forward,
        `zeta_zeros_on_line_from_nonvanishing] (r.toString ++ ".closure.txt")
    logInfo m!"NATIVE_FORWARD_HEIGHT_CLOSURE {r} {count}"
  for (r, required) in [
      (`RHLean.Analysis.ForwardHeightReturn.nativePNTError_vonKoch_of_forward,
        [`RHLean.Analysis.AlpogeThin.principalPsi_bound_of_zero_exclusion,
         `RHLean.Analysis.AlpogeThin.principalPsi_natCast_eq_nativePNTError,
         `RHLean.Analysis.AlpogeThin.explicitFormula_closed,
         `RHLean.Analysis.AlpogeThin.zerosWindow_closed,
         `Data.integral_forms_long_of_forward, `Data.heightLe_inv_ratio]),
      (`RHLean.Analysis.ForwardHeightReturn.principalCyclic_and_NNS_of_forward,
        [`RHLean.Analysis.AlpogeThin.nativePrincipalCyclicGm_eq_statementOCGz,
         `RHLean.Analysis.nativeAlpogeGz_eq_NNSHistory,
         `RHLean.Analysis.alpogeGzNNSHistory_eq_nativeCenteredHistory,
         `RHLean.Analysis.nativeAlpogeGz_rpow_le_iff_NNSUpper]),
      (`RHLean.Analysis.ForwardHeightReturn.candidateRemoval_of_forward,
        [`RHLean.Analysis.nativeAlpogeGz_eventual_rpow_iff_candidateRemoval,
         `RHLean.Analysis.AlpogeThin.principalGz_abs_le_of_zero_exclusion])] do
    let count ← ForwardCutAudit.recordClosure env r required
      [root,
       `RHLean.Analysis.AlpogeNativeBoundHandoff.riemannHypothesis_of_smallEpsilonWindowBound,
       `New.grh, `riemannHypothesis, `riemannHypothesis_of_forwardHeightComparison]
      (r.toString ++ ".closure.txt")
    logInfo m!"NATIVE_FORWARD_HEIGHT_CLOSURE {r} {count}"
  logInfo "NATIVE_FORWARD_HEIGHT_HANDOFF_CHECKED"
