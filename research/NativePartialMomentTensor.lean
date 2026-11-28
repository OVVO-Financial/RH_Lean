import RHLean.Analysis.PartialMomentSchurTarget
import «research.NativePrimitiveDeterminantCertificate»

/-!
# Partial-moment tensors with distinct prime indices

The sign parity sectors give an exact two-channel synthesis at every
tensor order. Removing repeated indices gives the elementary symmetric
tensor. Its square energy under the finite sign cube is independently
diagonal; this does not bound the distinguished untwisted value.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ArithmeticFunction.vonMangoldt
open Finset

namespace RHLean.Analysis.NativePartialTensor

def upper (a : ℝ) : ℝ := max a 0
def lower (a : ℝ) : ℝ := max (-a) 0

theorem upper_eq_partialUpper (a : ℝ) : upper a = partialUpper a 0 := by
  by_cases h : 0 ≤ a
  · simp [upper, partialUpper, h, max_eq_left h]
  · have hn : a ≤ 0 := le_of_not_ge h
    simp [upper, partialUpper, h, max_eq_right hn]

theorem lower_eq_partialLower (a : ℝ) : lower a = partialLower a 0 := by
  by_cases h : a < 0
  · simp [lower, partialLower, h, max_eq_left (neg_nonneg.mpr h.le)]
  · simp [lower, partialLower, h, max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]

theorem upper_sub_lower (a : ℝ) : upper a - lower a = a := by
  rw [upper_eq_partialUpper, lower_eq_partialLower, partialUpper_sub_partialLower, sub_zero]

/-- Literal compensated positive mass on a merge, not the total variance. -/
theorem merge_upper (a b : ℝ) :
    upper (a+b) = upper a + upper b - min (upper a+upper b) (lower a+lower b) := by
  have h : a+b = (upper a+upper b)-(lower a+lower b) := by
    linarith only [upper_sub_lower a, upper_sub_lower b]
  change max (a+b) 0 = _
  rw [h]
  by_cases hPN : upper a+upper b ≤ lower a+lower b
  · rw [min_eq_left hPN, max_eq_right (sub_nonpos.mpr hPN), sub_self]
  · have hNP : lower a+lower b ≤ upper a+upper b := le_of_not_ge hPN
    rw [min_eq_right hNP, max_eq_left (sub_nonneg.mpr hNP)]

/-- Exact one-sided binary aggregation at target zero. -/
theorem merge_upm (a b : ℝ) :
    upper (a+b)^2 = upper a^2+upper b^2+2*upper a*upper b -
      min (upper a+upper b) (lower a+lower b) *
        (2*(upper a+upper b)-min (upper a+upper b) (lower a+lower b)) := by
  rw [merge_upper a b]
  ring

/-- Even and odd numbers of lower factors, respectively. -/
def parityMul (u v : ℝ × ℝ) : ℝ × ℝ :=
  (u.1*v.1+u.2*v.2,u.1*v.2+u.2*v.1)

theorem parityMul_signed (u v : ℝ × ℝ) :
    (parityMul u v).1-(parityMul u v).2 = (u.1-u.2)*(v.1-v.2) := by
  simp only [parityMul]
  ring

def paritySectors : List ℝ → ℝ × ℝ
  | [] => (1,0)
  | a::v => parityMul (upper a,lower a) (paritySectors v)

theorem paritySectors_signed (v : List ℝ) :
    (paritySectors v).1-(paritySectors v).2 = v.prod := by
  induction v with
  | nil => simp [paritySectors]
  | cons a v ih =>
    rw [paritySectors, parityMul_signed, upper_sub_lower, ih, List.prod_cons]

theorem paritySectors_nonneg (v : List ℝ) :
    0 ≤ (paritySectors v).1 ∧ 0 ≤ (paritySectors v).2 := by
  induction v with
  | nil => norm_num [paritySectors]
  | cons a v ih =>
    have hu : 0 ≤ upper a := le_max_right _ _
    have hl : 0 ≤ lower a := le_max_right _ _
    exact ⟨add_nonneg (mul_nonneg hu ih.1) (mul_nonneg hl ih.2),
      add_nonneg (mul_nonneg hu ih.2) (mul_nonneg hl ih.1)⟩

/-- Degree k elementary symmetric coefficient, i.e. the distinct-seat
tensor divided by k!. The list positions are distinct prime labels
in the arithmetic specialization, even when two weights are equal. -/
def coeff : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], _+1 => 0
  | _::_, 0 => 1
  | a::v, k+1 => coeff v (k+1)+a*coeff v k

@[simp] theorem coeff_zero (v : List ℝ) : coeff v 0 = 1 := by
  cases v <;> rfl

theorem coeff_one (v : List ℝ) : coeff v 1 = v.sum := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [coeff, coeff_zero, ih, List.sum_cons]
    ring

/-- The exact repeated-index correction at order two. -/
theorem twice_coeff_two (v : List ℝ) :
    2*coeff v 2 = v.sum^2-(v.map fun a => a^2).sum := by
  induction v with
  | nil => norm_num [coeff]
  | cons a v ih =>
    simp only [coeff, coeff_one, List.sum_cons, List.map_cons]
    linear_combination ih

/-- The signed cubic on distinct indices: the diagonal and triple
collision sectors have explicit prices. -/
theorem six_coeff_three (v : List ℝ) :
    6*coeff v 3 = v.sum^3-3*v.sum*(v.map fun a => a^2).sum+
      2*(v.map fun a => a^3).sum := by
  induction v with
  | nil => norm_num [coeff]
  | cons a v ih =>
    have h := twice_coeff_two v
    simp only [coeff, List.sum_cons, List.map_cons]
    linear_combination ih + 3*a*h

/-- A finite exact average over independent sign choices on the
listed prime coordinates. This is a separate twist space, not an
assumption of random signs for the original prime sum. -/
def twistMean : List ℝ → (List ℝ → ℝ) → ℝ
  | [], f => f []
  | a::v, f => (twistMean v (fun w => f (a::w)) +
                 twistMean v (fun w => f ((-a)::w)))/2

theorem twistMean_const (v : List ℝ) (c : ℝ) :
    twistMean v (fun _ => c) = c := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [twistMean, ih]; ring

theorem twistMean_add (v : List ℝ) (f g : List ℝ → ℝ) :
    twistMean v (fun w => f w+g w) = twistMean v f+twistMean v g := by
  induction v generalizing f g with
  | nil => rfl
  | cons a v ih => simp only [twistMean, ih]; ring

theorem twistMean_mul (v : List ℝ) (c : ℝ) (f : List ℝ → ℝ) :
    twistMean v (fun w => c*f w) = c*twistMean v f := by
  induction v generalizing f with
  | nil => rfl
  | cons a v ih => simp only [twistMean, ih]; ring

/-- Inserting one new sign cancels the mixed covariance EXACTLY,
because the two actual twist choices are both included. -/
theorem twistMean_square_cons (a : ℝ) (v : List ℝ) (k : ℕ) :
    twistMean (a::v) (fun w => coeff w (k+1)^2) =
      twistMean v (fun w => coeff w (k+1)^2)+
        a^2*twistMean v (fun w => coeff w k^2) := by
  change (twistMean v (fun w => (coeff w (k+1)+a*coeff w k)^2)+
    twistMean v (fun w => (coeff w (k+1)+(-a)*coeff w k)^2))/2 = _
  rw [← twistMean_add]
  have h : (fun w : List ℝ => (coeff w (k+1)+a*coeff w k)^2+
      (coeff w (k+1)+(-a)*coeff w k)^2) =
      (fun w => 2*coeff w (k+1)^2+(2*a^2)*coeff w k^2) := by
    funext w
    ring
  rw [h, twistMean_add, twistMean_mul, twistMean_mul]
  ring

/-- Exact Parseval on the distinct-index signed tensor. The RHS is
only the diagonal elementary symmetric energy. -/
theorem twistMean_square (v : List ℝ) (k : ℕ) :
    twistMean v (fun w => coeff w k^2) = coeff (v.map fun a => a^2) k := by
  induction v generalizing k with
  | nil => cases k <;> norm_num [twistMean, coeff]
  | cons a v ih =>
    cases k with
    | zero => simp [twistMean_const]
    | succ k =>
      rw [twistMean_square_cons, ih, ih]
      rfl

private theorem coeff_le_sum_pow (v : List ℝ) (hv : ∀ a ∈ v, 0 ≤ a) (k : ℕ) :
    coeff v k ≤ v.sum^k := by
  induction v generalizing k with
  | nil => cases k <;> simp [coeff]
  | cons a v ih =>
    have ha : 0 ≤ a := hv a (by simp)
    have hv' : ∀ b ∈ v, 0 ≤ b := fun b hb => hv b (by simp [hb])
    have hs : 0 ≤ v.sum := List.sum_nonneg hv'
    cases k with
    | zero => simp
    | succ k =>
      simp only [coeff, List.sum_cons]
      calc
        _ ≤ v.sum^(k+1)+a*v.sum^k :=
          add_le_add (ih hv' (k+1)) (mul_le_mul_of_nonneg_left (ih hv' k) ha)
        _ = (a+v.sum)*v.sum^k := by rw [pow_succ]; ring
        _ ≤ (a+v.sum)*(a+v.sum)^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (by linarith) k) (add_nonneg ha hs)
        _ = _ := by rw [pow_succ']

/-- Independent diagonal bound at any fixed tensor degree. The
sharper factorial constant follows by the ordered distinct census. -/
theorem twistMean_square_le (v : List ℝ) (k : ℕ) :
    twistMean v (fun w => coeff w k^2) ≤ ((v.map fun a => a^2).sum)^k := by
  rw [twistMean_square]
  apply coeff_le_sum_pow
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact sq_nonneg b

/-- Actual original prime labels, with no stochastic substitution
in the coefficient weights. Proper powers are kept separately in
the complete signed source; their first moment must be paid. -/
def primeWeights (x : ℝ) : List ℝ :=
  ((Icc 1 ⌊x⌋₊).filter Nat.Prime).toList.map
    (fun p => -Real.log p * PrimitiveCertificate.residual ((p:ℝ)/x))

theorem native_prime_tensor_energy (x : ℝ) (k : ℕ) :
    twistMean (primeWeights x) (fun w => coeff w k^2) =
      coeff ((primeWeights x).map fun a => a^2) k :=
  twistMean_square _ _

theorem native_prime_tensor_energy_le (x : ℝ) (k : ℕ) :
    twistMean (primeWeights x) (fun w => coeff w k^2) ≤
      (((primeWeights x).map fun a => a^2).sum)^k :=
  twistMean_square_le _ _

end RHLean.Analysis.NativePartialTensor
