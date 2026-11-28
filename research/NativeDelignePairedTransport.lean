import Mathlib
import «research.NativePrimitiveDeterminantCertificate»

/-!
# Paired conjugate transport and the Deligne tensor-power mechanism

The projective character Gram is q I. Sandwiching an actual integral
operator between the two character factors, with denominator q once,
is multiplicative. Endpoint local recovery is controlled by the two
low-degree moment maps, including the conjugate. The affine trace
injection below measures exactly the second Fourier operation that
would have to be eliminated to obtain Deligne's square-root scale.
No estimate for the native signed residual is assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ArithmeticFunction
open Matrix Finset

namespace RHLean.Analysis.NativeDeligneTransport

section Transport

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {K : Type*} [Field K]

/-- Use a single normalization of the paired character factors. -/
def transport (q : K) (B C W : Matrix I I K) : Matrix I I K :=
  q⁻¹ • (B * W * C)

theorem transport_mul (q : K) (hq : q ≠ 0)
    (B C W V : Matrix I I K) (h : C * B = q • 1) :
    transport q B C W * transport q B C V =
      transport q B C (W * V) := by
  have hprod : (B * W * C) * (B * V * C) = q • (B * (W * V) * C) := by
    calc
      _ = B * W * (C * B) * V * C := by noncomm_ring
      _ = _ := by
        rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
        rw [Matrix.mul_assoc B W V]
  simp only [transport, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod]
  congr 1
  field_simp [hq]

theorem transport_one (q : K) (hq : q ≠ 0)
    (B C : Matrix I I K) (h : B * C = q • 1) :
    transport q B C 1 = 1 := by
  rw [transport, Matrix.mul_one, h, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- The denominator does not grow with the number of operations. -/
theorem transport_pow (q : K) (hq : q ≠ 0)
    (B C W : Matrix I I K) (h : C * B = q • 1) (h' : B * C = q • 1)
    (k : ℕ) : (transport q B C W)^k = transport q B C (W^k) := by
  induction k with
  | zero => simp only [pow_zero, transport_one q hq B C h']
  | succ k ih => simp only [pow_succ, ih, transport_mul q hq B C _ _ h]

theorem transport_trace (q : K) (hq : q ≠ 0)
    (B C W : Matrix I I K) (h : C * B = q • 1) :
    (transport q B C W).trace = W.trace := by
  rw [transport, Matrix.trace_smul, Matrix.trace_mul_cycle, h,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_smul,
    inv_mul_cancel₀ hq, one_smul]

theorem transport_power_trace (q : K) (hq : q ≠ 0)
    (B C W : Matrix I I K) (h : C * B = q • 1) (h' : B * C = q • 1)
    (k : ℕ) : ((transport q B C W)^k).trace = (W^k).trace := by
  rw [transport_pow q hq B C W h h', transport_trace q hq B C _ h]

omit [DecidableEq I] in
/-- At the degree-one embedding, B=P*Q factors through two moments.
The numerator B W C and its conjugate C W B are simultaneously
cleared by two pairs of moments on the same source vector. This is
the explicit linear factorization underlying the four-condition bill. -/
theorem paired_moment_recovery (P : Matrix I (Fin 2) K)
    (Q : Matrix (Fin 2) I K) (C W : Matrix I I K) (v : I → K)
    (h₁ : (Q * W * C) *ᵥ v = 0) (h₂ : Q *ᵥ v = 0) :
    (P * Q * W * C) *ᵥ v = 0 ∧ (C * W * P * Q) *ᵥ v = 0 := by
  constructor
  · calc
      _ = P *ᵥ ((Q * W * C) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h₁, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_zero]

end Transport

section RankOne

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {R : Type*} [CommRing R]

def outer (u v : I → R) : Matrix I I R := fun i j => u i * v j

omit [DecidableEq I] in
theorem outer_mul (u v w z : I → R) :
    outer u v * outer w z = (∑ i, v i*w i) • outer u z := by
  ext i j
  simp only [outer, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq I] in
theorem outer_trace (u v : I → R) :
    (outer u v).trace = ∑ i, v i*u i := by
  change (∑ i, u i * v i) = ∑ i, v i * u i
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem outer_pow_succ (u v : I → R) (k : ℕ) :
    outer u v ^ (k+1) = (∑ i, v i*u i)^k • outer u v := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = outer u v ^ (k+1) * outer u v := by rw [pow_succ]
      _ = _ := by rw [ih, Matrix.smul_mul, outer_mul, smul_smul, ← pow_succ]

theorem outer_power_trace (u v : I → R) (k : ℕ) :
    (outer u v ^ (k+1)).trace = (∑ i, v i*u i)^(k+1) := by
  rw [outer_pow_succ, Matrix.trace_smul, outer_trace, smul_eq_mul, pow_succ]

omit [DecidableEq I] in
theorem mul_outer (B : Matrix I I R) (u v : I → R) :
    B * outer u v = outer (B *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq I] in
theorem outer_mul_matrix (C : Matrix I I R) (u v : I → R) :
    outer u v * C = outer u (v ᵥ* C) := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.vecMul, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end RankOne

section Affine

variable {F : Type*} [Fintype F] [DecidableEq F]
variable {K : Type*} [Field K]

/-- When the summing row is the constant affine row, the q in the
projective character sum cancels the sole denominator literally.
This holds for every character and its conjugate. -/
theorem transport_outer (q : K) (hq : q ≠ 0)
    (B C : Matrix (Option F) (Option F) K) (v w : Option F → K)
    (h : w ᵥ* C = q • (Pi.single none 1 : Option F → K)) :
    transport q B C (outer v w) = outer (B *ᵥ v) (Pi.single none 1) := by
  rw [transport, mul_outer, outer_mul_matrix, h]
  ext i j
  simp only [outer, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hq]

/-- A literal zero seat provides an affine spectral readout: one can
recover the missing projective coordinate by a conjugate character
pairing. It is an exact injection on the nonzero signal line, but
contains a second Fourier operation. -/
theorem zero_seat_readout (q : K)
    (B C : Matrix (Option F) (Option F) K) (v : Option F → K)
    (hCB : C * B = q • 1) (t : F)
    (ht : v (some t) = 0) (hC : C (some t) none = 1) :
    (B *ᵥ v) none =
      ∑ s : F, -C (some t) (some s) * (B *ᵥ v) (some s) := by
  have h : (C *ᵥ (B *ᵥ v)) (some t) = 0 := by
    rw [Matrix.mulVec_mulVec, hCB, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, ht, smul_zero]
  have he : (B *ᵥ v) none +
      (∑ s : F, C (some t) (some s) * (B *ᵥ v) (some s)) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Fintype.sum_option, hC, one_mul] using h
  calc
    _ = -(∑ s : F, C (some t) (some s) * (B *ᵥ v) (some s)) := by
      linear_combination he
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring

/-- The affine-only rank-one carrier has exactly the same power
trace, once the literal zero-seat readout has been established. -/
theorem affine_power_trace (q : K)
    (B C : Matrix (Option F) (Option F) K) (v : Option F → K)
    (hCB : C * B = q • 1) (t : F)
    (ht : v (some t) = 0) (hC : C (some t) none = 1) (k : ℕ) :
    (outer (fun s : F => (B *ᵥ v) (some s))
      (fun s : F => -C (some t) (some s)) ^ (k+1)).trace =
      ((B *ᵥ v) none)^(k+1) := by
  rw [outer_power_trace, ← zero_seat_readout q B C v hCB t ht hC]

end Affine

section NativeSource

variable {I : Type*} [Fintype I]

/-- Floor the signed weights, rather than replacing their arithmetic
population. The total normalization cost is at most one per seat. -/
def rounded (c : ℝ) (f : I → ℝ) (i : I) : ℤ := ⌊c * f i⌋

theorem rounded_total (c : ℝ) (f : I → ℝ) :
    0 ≤ c * (∑ i, f i) - (∑ i, (rounded c f i : ℝ)) ∧
    c * (∑ i, f i) - (∑ i, (rounded c f i : ℝ)) ≤ (Fintype.card I : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Int.floor_le (c*f i))
  · calc
      _ ≤ ∑ _ : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h := Int.lt_floor_add_one (c*f i)
        unfold rounded
        linarith
      _ = _ := by simp

/-- The COMPLETE native calibrated von Mangoldt residual. No sign
sector or proper prime power is removed. The affine type has the
original integer labels and may be reindexed by the level field. -/
def nativeSource (x : ℝ) (N : ℕ) (i : Fin (N+1)) : ℝ :=
  -Λ i.val * PrimitiveCertificate.residual ((i.val:ℝ)/x)

def nativeRounded (x : ℝ) (N : ℕ) (c : ℝ) (i : Fin (N+1)) : ℤ :=
  rounded c (nativeSource x N) i

theorem nativeRounded_zero (x : ℝ) (N : ℕ) (c : ℝ) :
    nativeRounded x N c 0 = 0 := by
  simp [nativeRounded, rounded, nativeSource]

theorem nativeRounded_total (x : ℝ) (N : ℕ) (c : ℝ) :
    0 ≤ c * (∑ i : Fin (N+1), nativeSource x N i) -
      (∑ i : Fin (N+1), (nativeRounded x N c i : ℝ)) ∧
    c * (∑ i : Fin (N+1), nativeSource x N i) -
      (∑ i : Fin (N+1), (nativeRounded x N c i : ℝ)) ≤ (N+1:ℝ) := by
  simpa [nativeRounded] using rounded_total c (nativeSource x N)

end NativeSource

end RHLean.Analysis.NativeDeligneTransport
