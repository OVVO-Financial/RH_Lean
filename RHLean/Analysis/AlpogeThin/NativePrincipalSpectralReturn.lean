import RHLean.Analysis.AlpogeThin.Development.AutomorphicArithmetic.MeanSquareBounds.PsiThin
import RHLean.Analysis.AlpogeThin.Development.AutomorphicArithmetic.MeanSquareBounds.GIntegral
import RHLean.Analysis.AlpogeNativeBoundHandoff
import RHLean.Analysis.NativePNTErrorMass

/-! The principal explicit formula at height `T = u`, followed by the exact
Euler-centered tail integral. The spectral input is used only on the actual
zeros in the truncated sum and on their functional-equation reflections. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Finset MeasureTheory
open scoped BigOperators

namespace RHLean.Analysis.AlpogeThin

open private QH.pt_zero_sum QH.pt_zero_symm from
  RHLean.Analysis.AlpogeThin.Development.AutomorphicArithmetic.MeanSquareBounds.PsiThin

private abbrev principal := (1 : DirichletCharacter ℂ 1)

open Filter Topology in
/-- At a possible offending zero, raising the principal level retains its full order.
The pole-removing factor and every removed Euler factor are analytic units there. -/
theorem principal_level_preserves_zeta_order (M : ℕ) [NeZero M] {ρ : ℂ}
    (hρ : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunctionTrivChar₁ M) ρ =
      analyticOrderNatAt riemannZeta ρ := by
  classical
  let U (z : ℂ) := (z - 1) * ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-z))
  have hU : Differentiable ℂ U := by
    intro z
    apply (differentiableAt_id.sub_const _).mul
    refine DifferentiableAt.fun_finsetProd fun p hp ↦ ?_
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    fun_prop
  have hu : U ρ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h1)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      Formalism.ZeroFreeDirichlet.one_sub_prime_cpow_neg_ne_zero p (Nat.prime_of_mem_primeFactors hp) hρ)
  have he : DirichletCharacter.LFunctionTrivChar₁ M =ᶠ[𝓝 ρ] U * riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds h1] with z hz
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz, Pi.mul_apply, U, mul_assoc]
  rw [analyticOrderNatAt, analyticOrderAt_congr he,
    analyticOrderAt_mul (hU.analyticAt _) (differentiableOn_riemannZeta.analyticAt
      (isOpen_ne.mem_nhds h1)), (hU.analyticAt _).analyticOrderAt_eq_zero.mpr hu, zero_add]
  rfl

/-- The complete inclusive principal prime-power sum at the exact
square-root times log-squared scale, before the logarithms are absorbed
into a positive power in the centered-tail return. -/
theorem principalPsi_bound_of_zero_exclusion
    (hz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, 2 ≤ u →
      ‖PI.psi0 (1 : DirichletCharacter ℂ 1) u‖ ≤
        A * (u ^ (1 / 2 : ℝ) * (1 + Real.log u) ^ 2) := by
  classical
  have hp : principal.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  obtain ⟨F, hF, formula⟩ := explicitFormula_closed
  obtain ⟨C, hC, count⟩ := zerosWindow_closed
  let B := 6 * C * (3 / (1 / 2 : ℝ) + 4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have mass (T : ℝ) (hT : 1 ≤ T) :
      ∑ᶠ ρ ∈ PI.ZerosBelow principal T,
        (analyticOrderNatAt (DirichletCharacter.LFunction principal) ρ : ℝ) / ‖ρ‖ ≤
          B * (1 + Real.log T) ^ 2 := by
    apply QH.pt_zero_sum (lam := 1) (ka := 1 / 2) hC le_rfl (by norm_num)
      formula count principal hp (by simp) _ T hT
    intro ρ h0 h1 _ hzero
    have href := QH.pt_zero_symm hp h0 h1 hzero
    have hr : riemannZeta (1 - ρ) = 0 := by
      simpa only [principal, inv_one, DirichletCharacter.LFunction_modOne_eq] using href
    have hle := le_of_not_gt (fun hs => hz (1 - ρ) hs hr)
    rw [Complex.sub_re, Complex.one_re] at hle
    linarith
  refine ⟨F * (5 + B) + B, by positivity, ?_⟩
  intro u hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  let P := u ^ (1 / 2 : ℝ)
  let W := (1 + Real.log u) ^ 2
  have hP : 1 ≤ P := Real.one_le_rpow hu1 (by norm_num)
  have hP0 : 0 ≤ P := by linarith
  have hl := Real.log_nonneg hu1
  have hW : 1 ≤ W := by dsimp [W]; nlinarith [sq_nonneg (Real.log u)]
  have hWP : W ≤ P * W := le_mul_of_one_le_left (by linarith) hP
  obtain ⟨finite, ef⟩ := formula 1 principal hp u u hu le_rfl
  let z (ρ : ℂ) := (analyticOrderNatAt (DirichletCharacter.LFunction principal) ρ : ℂ) *
    ((u : ℂ) ^ ρ / ρ)
  have sum_bound : ‖∑ᶠ ρ ∈ PI.ZerosBelow principal u, z ρ‖ ≤ B * (P * W) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ finite]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun ρ =>
      P * ((analyticOrderNatAt (DirichletCharacter.LFunction principal) ρ : ℝ) / ‖ρ‖)) ?_).trans ?_)
    · intro ρ hρ
      have hzero := (finite.mem_toFinset.mp hρ).2.2.2
      have hr : ρ.re ≤ 1 / 2 := le_of_not_gt fun hs => hz ρ hs
        (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero)
      dsimp only [z]
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      calc _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction principal) ρ : ℝ) *
                  (P / ‖ρ‖) := by gcongr; exact Real.rpow_le_rpow_of_exponent_le hu1 hr
           _ = _ := by ring
    · rw [← Finset.mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ finite]
      exact (mul_le_mul_of_nonneg_left (mass u hu1) hP0).trans_eq (by ring)
  have low := mass 1 le_rfl
  simp only [Real.log_one, add_zero, one_pow, mul_one] at low
  have logprod : u * Real.log ((1 : ℕ) * u * u) ^ 2 / u = 4 * Real.log u ^ 2 := by
    rw [Nat.cast_one, one_mul, Real.log_mul hu0.ne' hu0.ne']
    field_simp
    ring
  rw [logprod, Nat.cast_one, one_mul] at ef
  have herr : ‖PI.psi0 principal u + ∑ᶠ ρ ∈ PI.ZerosBelow principal u, z ρ‖ ≤
      F * ((5 + B) * (P * W)) := by
    refine ef.trans (mul_le_mul_of_nonneg_left ?_ hF.le)
    have hs : Real.log u ^ 2 ≤ W := by dsimp [W]; nlinarith
    have hlW : Real.log u ≤ W := by dsimp [W]; nlinarith [sq_nonneg (Real.log u)]
    have h1 : B ≤ B * (P * W) := le_mul_of_one_le_right hB (hW.trans hWP)
    linarith
  calc
    ‖PI.psi0 principal u‖ =
      ‖(PI.psi0 principal u + ∑ᶠ ρ ∈ PI.ZerosBelow principal u, z ρ) -
        ∑ᶠ ρ ∈ PI.ZerosBelow principal u, z ρ‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add herr sum_bound).trans_eq (by ring))

/-- At a natural endpoint the principal explicit-formula source is exactly
the native Chebyshev error. Both sums include every prime power through `N`;
there is no half-weight endpoint or omitted proper-power correction. -/
theorem principalPsi_natCast_eq_nativePNTError (N : ℕ) :
    PI.psi0 (1 : DirichletCharacter ℂ 1) (N : ℝ) =
      (nativePNTError N : ℂ) := by
  classical
  have hprincipal (n : ℕ) :
      (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  simp only [PI.psi0, Nat.floor_natCast, hprincipal, mul_one, ite_true,
    nativePNTError, nativePsi, Complex.ofReal_sub, Complex.ofReal_sum]

/-- Absolute critical-power bound at each real argument of the original
principal ramp. The constant is chosen before the argument. -/
theorem principalGz_abs_le_of_zero_exclusion
    (hz : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
      |AlpogeNativeBoundHandoff.statementOCGz y| ≤ C * y ^ (1 / 2 + ε) := by
  obtain ⟨A, hA, ha⟩ := principalPsi_bound_of_zero_exclusion hz
  let α := 1 / 2 + ε
  let t := ε / 2
  let B := A * (1 + 1 / t) ^ 2
  have ht : 0 < t := by dsimp [t]; linarith
  have hα : α < 1 := by dsimp [α]; linarith
  have hB : 0 ≤ B := mul_nonneg hA (sq_nonneg _)
  have hpsi (u : ℝ) (hu : 2 ≤ u) : ‖PI.psi0 principal u‖ ≤ B * u ^ α := by
    have hu0 : 0 < u := by linarith
    have hp : 1 ≤ u ^ t := Real.one_le_rpow (by linarith) ht.le
    have hl := Real.log_le_rpow_div hu0.le ht
    have hs : 1 + Real.log u ≤ (1 + 1 / t) * u ^ t := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith
    have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ u)]) hs 2
    refine (ha u hu).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hu0.le _)) hA).trans_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast hu0.le]
    dsimp [α, t, B]
    rw [Real.rpow_add hu0]
    norm_num
    ring
  refine ⟨B / (1 - α), div_nonneg hB (by linarith), ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith
  have exponent : α - 2 < -1 := by linarith
  have htint := norm_integral_le_of_norm_le
    (μ := volume.restrict (Set.Ioi y))
    (f := fun u : ℝ => PI.psi0 principal u / (u : ℂ) ^ 2)
    ((integrableOn_Ioi_rpow_of_lt exponent hy0).const_mul B)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      have hu0 : 0 < u := hy0.trans hu
      have hb := hpsi u (hy.trans (le_of_lt hu))
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le,
        Real.rpow_sub hu0, Real.rpow_two, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hb (sq_nonneg _))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt exponent hy0] at htint
  have hg := QH.g_integral 1 principal DirichletCharacter.isPrimitive_one_level_one y (by linarith)
  have heq : QH.G0 principal y = (AlpogeNativeBoundHandoff.statementOCGz y : ℂ) := by
    simp only [QH.G0, principal, ite_true, Formalism.HermitianLattices.ZeroFreeRegionGL2.G1,
      AlpogeNativeBoundHandoff.statementOCGz, AlpogeNativeBoundHandoff.statementOCSz]
    congr 1
    ring
  rw [heq] at hg
  have hn := congrArg norm hg
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hy0.le] at hn
  refine hn.le.trans ((mul_le_mul_of_nonneg_left htint hy0.le).trans_eq ?_)
  have e : α - 2 + 1 = α - 1 := by ring
  rw [e, Real.rpow_sub hy0, Real.rpow_one]
  change _ = B / (1 - α) * y ^ α
  field_simp [hy0.ne', sub_ne_zero.mpr (ne_of_lt hα), sub_ne_zero.mpr (ne_of_gt hα)]
  ring

end RHLean.Analysis.AlpogeThin
