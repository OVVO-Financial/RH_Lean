import New.Endgame.OneSidedCriterion
import ForwardHeightAudit
import RHLean.Analysis.AlpogeThin.NativePrincipalSpectralReturn

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RHLean.Analysis.ForwardHeightReturn

open Complex DirichletCharacter Finset Filter Topology

/-- The residue function in the conclusion of the pinned `isPolar_primeError`. -/
noncomputable def fixedTwistResidue (d : Nat.Primes) (M : ℕ) [NeZero M] (s : ℂ) : ℂ :=
  (∑ ξ : DirichletCharacter ℂ M, (analyticOrderNatAt (entireL ξ) s -
      analyticOrderNatAt (entireL (quadTwist ξ d)) s : ℂ)) / M.totient / (s * (1 - s))

private theorem residue_of_twists (d : Nat.Primes) (M : ℕ) [NeZero M] (s : ℂ)
    (h : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) s ≠ 0) :
    fixedTwistResidue d M s = ((∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) s : ℕ) : ℂ) /
      M.totient / (s * (1 - s)) := by
  have H (ξ : DirichletCharacter ℂ M) :
      analyticOrderNatAt (entireL (quadTwist ξ d)) s = 0 :=
    (tendsto_sub_mul_logDeriv_entireL _).1.2 (h ξ)
  simp [fixedTwistResidue, H, Nat.cast_sum]

/-- Clearing the actual twisted residue leaves every copy of the native principal
zero, together with the nonnegative orders of the other characters. -/
theorem protected_principal_order (d : Nat.Primes) (M : ℕ) [NeZero M] {ρ : ℂ}
    (hρ : 0 < ρ.re) (h1 : ρ ≠ 1)
    (h : ∀ ξ : DirichletCharacter ℂ M, entireL (quadTwist ξ d) ρ ≠ 0) :
    (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ((M.totient : ℂ) * (ρ * (1 - ρ)) * fixedTwistResidue d M ρ).re := by
  classical
  have hφ : (M.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have cancel_denominator (v : ℂ) :
      (M.totient : ℂ) * (ρ * (1 - ρ)) * (v / M.totient / (ρ * (1 - ρ))) = v := by
    field_simp [hφ, Complex.ne_zero_of_re_pos hρ, sub_ne_zero.mpr h1.symm]
  have hp : analyticOrderNatAt (entireL (1 : DirichletCharacter ℂ M)) ρ =
      analyticOrderNatAt riemannZeta ρ := by
    rw [entireL, ite_eq_left rfl]
    exact AlpogeThin.principal_level_preserves_zeta_order M hρ h1
  rw [residue_of_twists d M ρ h, cancel_denominator, ← hp]
  exact_mod_cast Finset.single_le_sum
    (f := fun ξ : DirichletCharacter ℂ M ↦ analyticOrderNatAt (entireL ξ) ρ)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : DirichletCharacter ℂ M))

/-- The class fixed by the principal level has exactly the congruences required
in Alpöge's arithmetic parameters. -/
theorem fixed_modulus_congruence (d : Nat.Primes) (e : (d.val : ZMod 18480) = 9239) :
    18480 ∣ 2 * (d.val + 1) ∧ ¬18480 ∣ d.val + 1 := by
  constructor
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [e]
    rfl
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [e]
    intro hz
    exact (by norm_num : (9240 : ℕ) ≠ 0) (congrArg ZMod.val hz)

/-- Nonnegativity on the real axis for this same discriminant and the whole
fixed character family, including the totalized value at one. -/
theorem fixedTwist_real_nonneg (d : Nat.Primes) (M : ℕ) [NeZero M] {β y : ℝ}
    (hβ : 0 < β) (hy : 0 ≤ y)
    (free : ∀ (ξ : DirichletCharacter ℂ M) (s : ℂ), β ≤ s.re → |s.im| ≤ y →
      entireL (quadTwist ξ d) s ≠ 0) (x : ℝ) (hx : β < x) :
    0 ≤ (fixedTwistResidue d M (x : ℂ)).re := by
  classical
  rw [residue_of_twists d M x (fun ξ ↦ free ξ x hx.le (by simpa using hy))]
  rcases le_or_gt 1 x with x1 | x1
  · have allzero (ξ : DirichletCharacter ℂ M) :
        analyticOrderNatAt (entireL ξ) (x : ℂ) = 0 :=
      (tendsto_sub_mul_logDeriv_entireL ξ).1.2 (entireL_ne_zero ξ x1)
    simp [allzero]
  · let n := ∑ ξ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL ξ) (x : ℂ)
    change 0 ≤ ((n : ℂ) / (M.totient : ℂ) / ((x : ℂ) * (1 - x))).re
    have realvalue : ((n : ℂ) / (M.totient : ℂ) / ((x : ℂ) * (1 - x))) =
        (((n : ℝ) / (M.totient : ℝ) / (x * (1 - x)) : ℝ) : ℂ) := by push_cast; rfl
    rw [realvalue, Complex.ofReal_re]
    have hx0 := hβ.trans hx
    have hx1 := sub_pos.mpr x1
    positivity

/-- A zero of the literal native transform forces failure of the prime-error
estimate for one fixed prime in the prescribed class. The same prime works
for every character and throughout Landau's argument. -/
theorem exists_fixed_twist_detecting_native_zero (M : ℕ) [NeZero M] {a : ZMod M}
    {β : ℝ} {ρ : ℂ} (hβ : 1 / 2 < β) (near : β < ρ.re) (hz : riemannZeta ρ = 0)
    (ha : IsUnit a) (H : ∀ d : Nat.Primes, (d.val : ZMod M) = a →
      d.val % 8 = 7 ∧ M.Coprime d.val) :
    ∃ d : Nat.Primes, (d.val : ZMod M) = a ∧
      ¬ (∀ᶠ x in atTop, primeError d M x ≤ x ^ (β - 1)) := by
  have hρ : 0 < ρ.re := by linarith
  have h1 : ρ ≠ 1 := fun e ↦ riemannZeta_one_ne_zero (e ▸ hz)
  obtain ⟨m, hm, hmpos, _⟩ := alpogeNativeGzTransform_at_zero hρ hz
  obtain ⟨d, e, free⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha H
  refine ⟨d, e, fun bound ↦ ?_⟩
  have hmass := protected_principal_order d M hρ h1 (fun ξ ↦ free ξ ρ near.le le_rfl)
  have polar : IsPolar (fun v : ℝ ↦ primeError d M v.exp) (fixedTwistResidue d M) :=
    isPolar_primeError (H d e).1 (H d e).2
  have pos : 0 < β := by linarith
  have vanish := polar.landau pos (fixedTwist_real_nonneg d M pos (abs_nonneg ρ.im) free)
    (.mono (Real.tendsto_exp_atTop bound) (by simp [Real.exp_mul, mul_comm])) near
  have hle : (m : ℝ) ≤ 0 := by simpa only [hm, vanish, mul_zero, Complex.zero_re] using hmass
  exact (not_le_of_gt (show 0 < (m : ℝ) by exact_mod_cast hmpos)) hle

#print axioms exists_fixed_twist_detecting_native_zero

end RHLean.Analysis.ForwardHeightReturn

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `RHLean.Analysis.ForwardHeightReturn.exists_fixed_twist_detecting_native_zero
  let count ← ForwardCutAudit.recordClosure env root
    [`RHLean.Analysis.alpogeNativeGzTransform_at_zero,
     `RHLean.Analysis.AlpogeThin.principal_level_preserves_zeta_order,
     `RHLean.Analysis.ForwardHeightReturn.protected_principal_order,
     `RHLean.Analysis.ForwardHeightReturn.fixedTwist_real_nonneg,
     `exists_entireL_quadTwist_ne_zero, `isPolar_primeError, `IsPolar.landau]
    [`entireL_ne_zero_of_primeError_le, `Data.heightLe_volume_rows, `New.grh, `riemannHypothesis]
    "fixed-twist-kernel-closure.txt"
  logInfo m!"FIXED_TWIST_PROOF_CLOSURE {count}"
