import Mathlib
import «research.VF_MID_FLOOR_LI_SIGNED_POPULATION_BALANCE»

/-!
# Exact sign persistence for the literal floor-Li arrival tensor

The primitive actual-prime/floor-Li mismatch is ternary. Its nonzero
unit counts yield a Krawtchouk generating polynomial. The recurrence
and its sign-persistence bound are proved independently of prime
distribution. The upper bound on the FIRST compensation order of the
actual population is not asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial Finset

namespace RHLean.Analysis.NativeLiFanTensor

def countPolynomial (p n : ℕ) : ℝ[X] := (1+X)^p*(1-X)^n

def countCoeff (p n k : ℕ) : ℝ := (countPolynomial p n).coeff k

private theorem positive_ode (p : ℕ) :
    (1-X^2)*derivative ((1+X:ℝ[X])^p) =
      C (p:ℝ)*(1-X)*(1+X)^p := by
  cases p with
  | zero => simp
  | succ p =>
    simp only [derivative_pow_succ, derivative_add, derivative_one,
      derivative_X, zero_add, mul_one]
    rw [pow_succ (1+X:ℝ[X]) p]
    push_cast
    ring

private theorem negative_ode (n : ℕ) :
    (1-X^2)*derivative ((1-X:ℝ[X])^n) =
      -(C (n:ℝ))*(1+X)*(1-X)^n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [derivative_pow_succ, derivative_sub, derivative_one,
      derivative_X, zero_sub]
    rw [pow_succ (1-X:ℝ[X]) n]
    push_cast
    ring

/-- The differential identity of the literal two-sign product. -/
theorem count_differential (p n : ℕ) :
    (1-X^2)*derivative (countPolynomial p n) =
      (C ((p:ℝ)-n)-C ((p:ℝ)+n)*X)*countPolynomial p n := by
  unfold countPolynomial
  rw [derivative_mul]
  calc
    _ = ((1-X^2)*derivative ((1+X:ℝ[X])^p))*(1-X)^n +
          (1+X)^p*((1-X^2)*derivative ((1-X:ℝ[X])^n)) := by ring
    _ = _ := by rw [positive_ode, negative_ode, map_sub, map_add]; ring

private theorem count_differential' (p n : ℕ) :
    derivative (countPolynomial p n)-derivative (countPolynomial p n)*X^2 =
      C ((p:ℝ)-n)*countPolynomial p n-(C ((p:ℝ)+n)*countPolynomial p n)*X := by
  calc
    _ = (1-X^2)*derivative (countPolynomial p n) := by ring
    _ = _ := by rw [count_differential]; ring

@[simp] theorem countCoeff_zero (p n : ℕ) : countCoeff p n 0 = 1 := by
  simp [countCoeff, countPolynomial, coeff_zero_eq_eval_zero]

theorem countCoeff_one (p n : ℕ) : countCoeff p n 1 = (p:ℝ)-n := by
  have h := congrArg (fun f : ℝ[X] => f.coeff 0) (count_differential' p n)
  have hz : (countPolynomial p n).coeff 0 = 1 := countCoeff_zero p n
  simpa [coeff_sub, coeff_derivative, coeff_mul_X_pow', coeff_C_mul,
    coeff_mul_X_zero, countCoeff, hz] using h

private theorem derivative_shift (f : ℝ[X]) (k : ℕ) :
    (derivative f*X^2).coeff (k+1) = (k:ℝ)*f.coeff k := by
  cases k with
  | zero => simp [coeff_mul_X_pow']
  | succ k =>
    change (derivative f*X^2).coeff (k+2) = ((k+1:ℕ):ℝ)*f.coeff (k+1)
    rw [coeff_mul_X_pow, coeff_derivative]
    push_cast
    ring

/-- Krawtchouk recurrence, with natural order shifted to avoid
truncated subtraction in the previous coefficient. -/
theorem count_recurrence (p n k : ℕ) :
    ((k:ℝ)+2)*countCoeff p n (k+2) =
      ((p:ℝ)-n)*countCoeff p n (k+1)-((p:ℝ)+n-k)*countCoeff p n k := by
  have h := congrArg (fun f : ℝ[X] => f.coeff (k+1)) (count_differential' p n)
  simp only [coeff_sub, coeff_derivative, derivative_shift, coeff_C_mul,
    coeff_mul_X] at h
  push_cast at h
  unfold countCoeff
  linarith only [h]

/-- Quantitative positive-ratio propagation. This is an elementary
theorem about the proven unit-sign recurrence, not a hypothesis on RH. -/
theorem recurrence_persistence (A D : ℝ) (e : ℕ → ℝ)
    (h0 : e 0 = 1) (h1 : e 1 = A)
    (hrec : ∀ k : ℕ, ((k:ℝ)+2)*e (k+2) =
      A*e (k+1)-(D-(k:ℝ))*e k)
    (hA : 0 < A) (hD : 0 ≤ D) (K : ℕ)
    (hbudget : 4*(K:ℝ)*D ≤ A^2) (k : ℕ) (hk : k < K) :
    0 < e k ∧ 0 < e (k+1) ∧ A*e k ≤ 2*((k:ℝ)+1)*e (k+1) := by
  induction k with
  | zero =>
    simp only [h0, zero_add, Nat.cast_zero, h1]
    exact ⟨by norm_num, hA, by linarith⟩
  | succ k ih =>
    have hi := ih (by omega)
    have hki : (k:ℝ)+1 ≤ (K:ℝ) := by
      exact_mod_cast (show k+1 ≤ K by omega)
    have hb : 4*((k:ℝ)+1)*D ≤ A^2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hki (by norm_num)) hD).trans hbudget
    have hscaled1 := mul_le_mul_of_nonneg_left hi.2.2 (show 0 ≤ 2*D by positivity)
    have hscaled2 := mul_le_mul_of_nonneg_right hb hi.2.1.le
    have hm : A*(2*D*e k) ≤ A*(A*e (k+1)) := by
      nlinarith only [hscaled1,hscaled2]
    have hc := le_of_mul_le_mul_left hm hA
    have hnext : A*e (k+1) ≤ 2*((k:ℝ)+2)*e (k+2) := by
      nlinarith only [hrec k,hc,mul_nonneg (show 0 ≤ (k:ℝ) by positivity) hi.1.le]
    have hpos : 0 < e (k+2) := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2*((k:ℝ)+2) by positivity) h
      linarith only [hnext, hh, mul_pos hA hi.2.1]
    refine ⟨hi.2.1,hpos,?_⟩
    simpa only [Nat.cast_succ, add_assoc, one_add_one_eq_two] using hnext

theorem count_persistence (p n K k : ℕ) (hA : 0 < (p:ℝ)-n)
    (hb : 4*(K:ℝ)*((p:ℝ)+n) ≤ ((p:ℝ)-n)^2) (hk : k < K) :
    0 < countCoeff p n (k+1) :=
  (recurrence_persistence ((p:ℝ)-n) ((p:ℝ)+n) (countCoeff p n)
    (countCoeff_zero p n) (countCoeff_one p n) (count_recurrence p n)
    hA (by positivity) K hb k hk).2.1

/-- A nonpositive coefficient bounds the squared first moment. The
actual first compensation order remains an independent arithmetic task. -/
theorem count_nonpositive_bound (p n k : ℕ) (hA : 0 < (p:ℝ)-n)
    (hc : countCoeff p n (k+1) ≤ 0) :
    ((p:ℝ)-n)^2 < 4*((k+1:ℕ):ℝ)*((p:ℝ)+n) := by
  by_contra! hb
  exact (not_lt_of_ge hc) (count_persistence p n (k+1) k hA hb (by omega))

/-- Counts of the existing ACTUAL ternary mismatch population from
the original square 4 to the original square R^2. -/
def actualPositive (R : ℕ) : ℕ :=
  (vfMidFloorLiPositiveMismatchPopulation 4 (R^2)).toNat

def actualNegative (R : ℕ) : ℕ :=
  (vfMidFloorLiNegativeMismatchPopulation 4 (R^2)).toNat

def actualTensor (R k : ℕ) : ℝ :=
  countCoeff (actualPositive R) (actualNegative R) k

/-- The first tensor coefficient is exactly the original endpoint
backlog change, not a new count proxy. -/
theorem actualTensor_one (R : ℕ) (hR : 2 ≤ R) :
    actualTensor R 1 =
      ((vfMidPrimeFloorLiBacklog R:ℤ):ℝ)-((vfMidPrimeFloorLiBacklog 2:ℤ):ℝ) := by
  have hp : 0 ≤ vfMidFloorLiPositiveMismatchPopulation 4 (R^2) := by
    unfold vfMidFloorLiPositiveMismatchPopulation
    exact sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hn : 0 ≤ vfMidFloorLiNegativeMismatchPopulation 4 (R^2) := by
    unfold vfMidFloorLiNegativeMismatchPopulation
    exact sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hR2 : 4 ≤ R^2 := by nlinarith
  have hh := vfMidFloorLiSignedPopulationBalance_eq_backlog_increment hR2
    (vfMidFloorLiPrimitiveTernaryOn_of_four_le (A:=4) (B:=R^2) (by decide))
  have h4 : vfMidPrimeFloorLiIntegerBacklog 4 = vfMidPrimeFloorLiBacklog 2 := by
    simpa using vfMidPrimeFloorLiIntegerBacklog_sq 2
  rw [vfMidPrimeFloorLiIntegerBacklog_sq R,h4] at hh
  unfold vfMidFloorLiSignedPopulationBalance at hh
  have hz : (actualPositive R:ℤ)-(actualNegative R:ℤ) =
      vfMidPrimeFloorLiBacklog R-vfMidPrimeFloorLiBacklog 2 := by
    unfold actualPositive actualNegative
    rw [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hn]
    exact hh
  rw [actualTensor,countCoeff_one]
  exact_mod_cast hz

end RHLean.Analysis.NativeLiFanTensor
