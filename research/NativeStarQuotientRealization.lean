import «research.NativeSignSchurHandoff»
import «research.NativePhysicalJetTransport»

/-!
# A common integral quotient for the original physical stars

Subtract the root layer reading from each leaf reading. This maps the
original r-column star to an invertible r-by-r integral matrix, without
allocating a source direction to the anchor. Its determinant is exactly
the existing all-ones anchor reading, so the already paid angular error
compares its signed relative volume with the original measured star.

The construction is common to both depth profiles and uses the original
Hasse inverse. It does not identify a source twist with a change of the
native depth profile, and does not prove the final signed height bound.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open RHLean.Geometry.NativePrimeExponentJet

namespace RHLean.Analysis.AlpogeThin.SlotProjector.StarQuotient

open TrueZeroSchur SignSchurHandoff

/-- The pinned ordinary matrix product with all three dimensions explicit.
The generic scalar assumptions pin Mathlib's ordinary rectangular `HMul`
instance, and the body retains that multiplication head for matrix rewrites. -/
abbrev matrixProduct {I J K R : Type*} [Fintype J] [Mul R] [AddCommMonoid R]
    (A : Matrix I J R) (B : Matrix J K R) : Matrix I K R :=
  @HMul.hMul (Matrix I J R) (Matrix J K R) (Matrix I K R)
    (inferInstanceAs (HMul (Matrix I J R) (Matrix J K R) (Matrix I K R))) A B

/-- The common integer quotient by the constant layer direction. -/
def difference {r : ℕ} : Matrix (Fin r) (Fin (r+1)) ℤ :=
  fun i j => (if j=i.succ then 1 else 0)-(if j=0 then 1 else 0)

/-- The literal original star amplitudes before repetition on addresses. -/
def star {r : ℕ} (D : Fin (r+1) → ℕ) : Matrix (Fin (r+1)) (Fin r) ℤ :=
  fun i j => starColumn D j i 0

/-- The quotient keeps every original root and leaf amplitude. -/
def amplitudeQuotient {r : ℕ} (D : Fin (r+1) → ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => (if i=j then (D i.succ:ℤ) else 0)+(D 0:ℤ)

theorem difference_star {r : ℕ} (D : Fin (r+1) → ℕ) :
    matrixProduct (difference (r := r)) (star D) = amplitudeQuotient D := by
  change (difference (r := r) * star D : Matrix (Fin r) (Fin r) ℤ) =
    amplitudeQuotient D
  ext i j
  simp only [Matrix.mul_apply, difference, sub_mul, Finset.sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hij : i=j
  · subst j
    simp [star, starColumn, amplitudeQuotient, (Fin.succ_ne_zero i).symm]
  · simp [star, starColumn, amplitudeQuotient, hij, (Fin.succ_ne_zero j).symm]

/-- This is the existing anchored determinant, with no lost rank. -/
theorem amplitudeQuotient_det {r : ℕ} (D : Fin (r+1) → ℕ)
    (hD : ∀ i, 0 < D i) :
    ((amplitudeQuotient D).map (Int.castRingHom ℝ)).det =
      ∑ i, (wheelNormal D i:ℝ) := by
  let A := amplitude (fun i => (D i:ℝ)) (fun _ => 1)
  have h00 : A 0 0 = 1 := rfl
  have hs : schur A = (amplitudeQuotient D).map (Int.castRingHom ℝ) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [schur, A, amplitude, amplitudeQuotient, (Fin.succ_ne_zero i).symm]
    · simp [schur, A, amplitude, amplitudeQuotient, hij, (Fin.succ_ne_zero j).symm]
  have hd := schur_det A (by rw [h00]; norm_num)
  rw [h00, one_mul, hs] at hd
  rw [← hd]
  simpa [A] using amplitude_det D hD (fun _ => 1)

theorem amplitudeQuotient_det_pos {r : ℕ} (D : Fin (r+1) → ℕ)
    (hD : ∀ i, 0 < D i) :
    0 < ((amplitudeQuotient D).map (Int.castRingHom ℝ)).det := by
  rw [amplitudeQuotient_det D hD]
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact_mod_cast (Finset.prod_pos (fun j _ => hD j) : 0 < wheelNormal D i)

/-- Select an existing address in every original nonempty layer. -/
def selected {r : ℕ} (S : Fin (r+1) → Finset ℕ)
    (hS : ∀ i, (S i).Nonempty) (i : Fin (r+1)) : Address S :=
  ⟨i, ⟨Classical.choose (hS i), Classical.choose_spec (hS i)⟩⟩

def addressRead {r : ℕ} (S : Fin (r+1) → Finset ℕ)
    (hS : ∀ i, (S i).Nonempty) : Matrix (Fin (r+1)) (Address S) ℤ :=
  fun i a => if a=selected S hS i then 1 else 0

theorem addressRead_columns {r : ℕ} (S : Fin (r+1) → Finset ℕ)
    (hS : ∀ i, (S i).Nonempty) (D : Fin (r+1) → ℕ) :
    matrixProduct (addressRead S hS) (columns S D) = star D := by
  change (addressRead S hS * columns S D : Matrix (Fin (r+1)) (Fin r) ℤ) =
    star D
  ext i j
  simp only [Matrix.mul_apply, addressRead, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- One integral decoder for all depth profiles on the same physical rows. -/
def physicalQuotient {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    Matrix (Fin r) (Address (bands h v)) ℤ :=
  matrixProduct (matrixProduct (difference (r := r)) (addressRead (bands h v) hne))
    (translation (PhysicalJet.profile h v hne) (-1))

theorem physicalQuotient_columns {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (r+1) → ℕ) :
    physicalQuotient h v hne *
      (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D) =
        amplitudeQuotient D := by
  have hread :
      (addressRead (bands h v) hne * columns (bands h v) D :
        Matrix (Fin (r+1)) (Fin r) ℤ) = star D :=
    addressRead_columns (bands h v) hne D
  have hstar :
      (difference (r := r) * star D : Matrix (Fin r) (Fin r) ℤ) =
        amplitudeQuotient D := difference_star D
  change (((difference (r := r) * addressRead (bands h v) hne) *
      translation (PhysicalJet.profile h v hne) (-1)) *
      (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D) :
        Matrix (Fin r) (Fin r) ℤ) = amplitudeQuotient D
  rw [Matrix.mul_assoc, PhysicalJet.physical_decode, Matrix.mul_assoc, hread, hstar]

/-- On r actual source columns, the physical realization is precisely an
integer recombination of those same columns. This also applies over ℂ. -/
theorem source_realization {K I : Type*} [CommRing K] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v : ℝ) (hne : ∀ i, (bands h v i).Nonempty)
    (D : Fin (r+1) → ℕ) (Y : Matrix I (Fin r) K) :
    (Y * (physicalQuotient h v hne).map (Int.castRingHom K)) *
      (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D).map
        (Int.castRingHom K) = Y * (amplitudeQuotient D).map (Int.castRingHom K) := by
  rw [Matrix.mul_assoc, ← Matrix.map_mul, physicalQuotient_columns]

/-- Every measured Gram of the realized frame has the exact quotient
determinant factor; there is no ambient-coordinate determinant factor. -/
theorem realized_gram_det {I : Type*} [Fintype I] {r : ℕ}
    (D : Fin (r+1) → ℕ) (hD : ∀ i, 0 < D i) (Y : Matrix I (Fin r) ℝ) :
    (WheelNNS.coDiv (Y * (amplitudeQuotient D).map (Int.castRingHom ℝ))).det =
      (WheelNNS.coDiv Y).det * (∑ i, (wheelNormal D i:ℝ))^2 := by
  rw [WheelNNS.coDiv_eq, WheelNNS.coDiv_eq, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Y.transpose Y,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, amplitudeQuotient_det D hD]
  ring

def realizedLogVolume {I : Type*} [Fintype I] {r : ℕ}
    (Y : Matrix I (Fin r) ℝ) (D : Fin (r+1) → ℕ) : ℝ :=
  Real.log (WheelNNS.coDiv (Y * (amplitudeQuotient D).map (Int.castRingHom ℝ))).det/2

/-- The relative volume is exactly the old all-ones-anchor comparison.
The measured source Gram cancels between the two original profiles. -/
theorem realized_relative {I : Type*} [Fintype I] {r : ℕ}
    (S : Fin (r+1) → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (D E : Fin (r+1) → ℕ) (hD : ∀ i, 0 < D i) (hE : ∀ i, 0 < E i)
    (Y : Matrix I (Fin r) ℝ) (hY : (WheelNNS.coDiv Y).det ≠ 0) :
    realizedLogVolume Y D-realizedLogVolume Y E =
      anchorVolume S D-anchorVolume S E := by
  have hL : (∏ i, ((S i).card:ℝ)) ≠ 0 :=
    (Finset.prod_pos (fun i _ => by exact_mod_cast (hS i).card_pos)).ne'
  have qD : (∑ i, (wheelNormal D i:ℝ)) ≠ 0 := by
    rw [← amplitudeQuotient_det D hD]
    exact (amplitudeQuotient_det_pos D hD).ne'
  have qE : (∑ i, (wheelNormal E i:ℝ)) ≠ 0 := by
    rw [← amplitudeQuotient_det E hE]
    exact (amplitudeQuotient_det_pos E hE).ne'
  unfold realizedLogVolume anchorVolume
  rw [realized_gram_det D hD, realized_gram_det E hE,
    augmented_det S D hD, augmented_det S E hE]
  simp only [mul_one]
  rw [Real.log_mul hY (pow_ne_zero _ qD), Real.log_mul hY (pow_ne_zero _ qE),
    Real.log_mul hL (pow_ne_zero _ qD), Real.log_mul hL (pow_ne_zero _ qE)]
  ring

/-- The quotient realization retains the original signed log-volume
comparison with exactly the previously proved angular price. -/
theorem realized_relative_price {I : Type*} [Fintype I] {r : ℕ}
    (S : Fin (r+1) → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (D E : Fin (r+1) → ℕ) (hD : ∀ i, 0 < D i) (hE : ∀ i, 0 < E i)
    (Y : Matrix I (Fin r) ℝ) (hY : (WheelNNS.coDiv Y).det ≠ 0)
    (m : ℝ) (hm : 0 < m) (hmin : ∀ i, m ≤ ((S i).card:ℝ)) :
    |(realizedLogVolume Y D-realizedLogVolume Y E)-
      (logVolume S D-logVolume S E)| ≤
      (Real.log (∑ i, ((S i).card:ℝ))-Real.log m)/2 := by
  rw [realized_relative S hS D E hD hE Y hY]
  exact anchor_relative_price S D E hS hD hE m hm hmin

end RHLean.Analysis.AlpogeThin.SlotProjector.StarQuotient

