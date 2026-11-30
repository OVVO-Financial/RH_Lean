import «research.NativePositiveTwist»

/-!
# Integral positive fits of the original paired depth profiles

The capacity inequality `alpha <= 2 * beta` absorbs negative signed
exponents in the original positive baseline. The construction is an explicit
polynomial in the two integral quadratic roots. It is integral at every
embedding, and at a selected unit root it reads the original alpha-depth.

This file does not assert a signed asymptotic estimate or identify a theta
projection with the physical Hasse map.
-/

set_option autoImplicit false
noncomputable section

namespace RHLean.Analysis.NativePositiveTwist

/-- The integral expression for `N^alpha * a^(beta-alpha)` when `a*b=N^2`.
The second branch uses the companion root, never a negative power. -/
def pairedDepth {R : Type*} [CommSemiring R] (N a b : R) (alpha beta : ℕ) : R :=
  if alpha ≤ beta then N ^ alpha * a ^ (beta - alpha)
  else N ^ (2 * beta - alpha) * b ^ (alpha - beta)

/-- Exact multiplicative reading, including the negative signed branch. -/
theorem pairedDepth_reading {R : Type*} [CommSemiring R]
    (N a b : R) (alpha beta : ℕ) (hp : a * b = N ^ 2)
    (hcap : alpha ≤ 2 * beta) :
    pairedDepth N a b alpha beta * a ^ alpha = N ^ alpha * a ^ beta := by
  by_cases h : alpha ≤ beta
  · rw [pairedDepth, ite_eq_left h, mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  · have he : (2 * beta - alpha) + 2 * (alpha - beta) = alpha := by omega
    have hs : (alpha - beta) + beta = alpha := by omega
    have hr : b ^ (alpha - beta) * a ^ alpha =
        (N ^ 2) ^ (alpha - beta) * a ^ beta := by
      calc
        _ = b ^ (alpha - beta) * (a ^ (alpha - beta) * a ^ beta) := by
          rw [← pow_add, hs]
        _ = (b * a) ^ (alpha - beta) * a ^ beta := by
          rw [mul_pow]
          ring
        _ = _ := by rw [mul_comm b a, hp]
    rw [pairedDepth, ite_eq_right h, mul_assoc, hr, ← mul_assoc,
      ← pow_mul, ← pow_add, he]

/-- Both original profiles in the same half-capacity interval meet the
condition required by the integral fit, in either direction. -/
theorem paired_capacity {alpha beta depth : ℕ}
    (ha : alpha ≤ depth) (hb : beta ≤ depth)
    (hal : depth ≤ 2 * alpha) (hbl : depth ≤ 2 * beta) :
    alpha ≤ 2 * beta ∧ beta ≤ 2 * alpha :=
  ⟨ha.trans hbl, hb.trans hal⟩

/-- The actual positive quadratic roots produce an algebraic integer.
There is no rational clearing factor and no denominator at another embedding. -/
theorem pairedDepth_integral (n alpha beta : ℕ) :
    IsIntegral ℤ (pairedDepth (n : ℂ) (upper n : ℂ) (lower n : ℂ) alpha beta) := by
  unfold pairedDepth
  split_ifs
  · exact ((isIntegral_natCast n).pow _).mul ((root_integral n).1.pow _)
  · exact ((isIntegral_natCast n).pow _).mul ((root_integral n).2.pow _)

/-- Local integrality of the same polynomial at every embedding. -/
theorem pairedDepth_norm_le_one {K : Type*} [NormedField K]
    (N a b : K) (alpha beta : ℕ)
    (hN : ‖N‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖pairedDepth N a b alpha beta‖ ≤ 1 := by
  unfold pairedDepth
  split_ifs <;> rw [norm_mul, norm_pow, norm_pow]
  · exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg N) hN)).trans
        (pow_le_one₀ (norm_nonneg a) ha)
  · exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_le_one₀ (norm_nonneg N) hN)).trans
        (pow_le_one₀ (norm_nonneg b) hb)

/-- At the selected unit root the fitted beta-profile reads exactly the
original alpha-profile, with the original capacity inequality retained. -/
theorem pairedDepth_selected_norm {K : Type*} [NormedField K]
    (N a b : K) (alpha beta : ℕ) (hp : a * b = N ^ 2)
    (ha : ‖a‖ = 1) (hcap : alpha ≤ 2 * beta) :
    ‖pairedDepth N a b alpha beta‖ = ‖N‖ ^ alpha := by
  have hb : ‖b‖ = ‖N‖ ^ 2 := by
    have h := congrArg norm hp
    simpa only [norm_mul, norm_pow, ha, one_mul] using h
  by_cases h : alpha ≤ beta
  · simp [pairedDepth, h, norm_mul, norm_pow, ha]
  · have he : (2 * beta - alpha) + 2 * (alpha - beta) = alpha := by omega
    rw [pairedDepth, ite_eq_right h, norm_mul, norm_pow, norm_pow, hb,
      ← pow_mul, ← pow_add, he]

end RHLean.Analysis.NativePositiveTwist
