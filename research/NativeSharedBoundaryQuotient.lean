import «research.NativeStarQuotientRealization»

/-!
# One integral boundary decoder for every original width

The upper endpoint of each nonempty band is independent of the width.
Read the full-prefix inverse Hasse matrix at those same integer endpoints.
Its restriction to any original width interval is the corresponding row
of that interval's already proved integral inverse. Thus one map on the
shared positive prefix recovers every original layer and depth profile.

The fixed-width section below uses the actual layer indicators and their
actual Hasse translates. It is an integral right inverse. The quotient by
the constant layer direction therefore has an integral right inverse too.
These are statements on the shared address space: repeated widths do not
create additional independent source directions. No source theta action,
near-full source rank, or signed endpoint estimate is asserted.

Hosted verification required; no local Lean execution.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open RHLean.Geometry.NativePrimeExponentJet

namespace RHLean.Analysis.AlpogeThin.SlotProjector.SharedBoundaryQuotient

open PhysicalJet StarQuotient

/-- The same original upper endpoint belongs to its band at every
admissible width. No additional address is introduced. -/
theorem boundary_mem {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (i : Fin (r+1)) :
    ⌊h i⌋₊ ∈ bands h v i :=
  WheelNNS.boundary_mem h v hne i

def boundaryAddress {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (i : Fin (r+1)) :
    Address (bands h v) :=
  ⟨i, ⟨⌊h i⌋₊, boundary_mem h v hne i⟩⟩

/-- A fixed admissible width certifies that each fixed endpoint lies in
the common positive prefix. Its integer value is independent of that choice. -/
def boundaryPrefix {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (i : Fin (r+1)) :
    Prefix ⌊h 0⌋₊ :=
  physicalEmbedding h v₀ hne₀ (boundaryAddress h v₀ hne₀ i)

@[simp] theorem boundaryPrefix_val {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (i : Fin (r+1)) :
    (boundaryPrefix h v₀ hne₀ i).val = ⌊h i⌋₊ :=
  physicalEmbedding_val h v₀ hne₀ (boundaryAddress h v₀ hne₀ i)

theorem boundaryPrefix_eq {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (i : Fin (r+1)) :
    boundaryPrefix h v₀ hne₀ i =
      physicalEmbedding h v hne (boundaryAddress h v hne i) := by
  apply Subtype.ext
  exact (boundaryPrefix_val h v₀ hne₀ i).trans
    (physicalEmbedding_val h v hne (boundaryAddress h v hne i)).symm

/-- Zero insertion into the shared prefix, at the original integer
addresses. It does not duplicate a site when a width is repeated. -/
def inclusion {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    Matrix (Prefix ⌊h 0⌋₊) (Address (bands h v)) ℤ :=
  fun k a => if k = physicalEmbedding h v hne a then 1 else 0

def boundaryRead {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    Matrix (Fin (r+1)) (Address (bands h v)) ℤ :=
  fun i a => if a = boundaryAddress h v hne i then 1 else 0

/-- One integer matrix on the shared prefix, independent of the varying
width and of all depth profiles. -/
def decoder {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    Matrix (Fin (r+1)) (Prefix ⌊h 0⌋₊) ℤ :=
  fun i k => translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1)
    (boundaryPrefix h v₀ hne₀ i) k

/-- The reference width certifies membership but does not change the map. -/
theorem decoder_independent {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v₁ : ℝ)
    (hne₁ : ∀ i, (bands h v₁ i).Nonempty) :
    decoder h v₀ hne₀ = decoder h v₁ hne₁ := by
  ext i k
  change translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1)
      (boundaryPrefix h v₀ hne₀ i) k =
    translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1)
      (physicalEmbedding h v₁ hne₁ (boundaryAddress h v₁ hne₁ i)) k
  rw [boundaryPrefix_eq h v₀ hne₀ v₁ hne₁ i]

/-- The shared inverse row restricts to the existing physical inverse.
The divisibility-convex interval inverse is already proved upstream. -/
theorem decoder_inclusion {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    matrixProduct (decoder h v₀ hne₀) (inclusion h v hne) =
      matrixProduct (boundaryRead h v hne)
        (translation (profile h v hne) (-1)) := by
  change (decoder h v₀ hne₀ * inclusion h v hne :
      Matrix (Fin (r+1)) (Address (bands h v)) ℤ) =
    boundaryRead h v hne * translation (profile h v hne) (-1)
  ext i a
  simp only [Matrix.mul_apply, inclusion, boundaryRead, mul_ite, ite_mul,
    mul_one, mul_zero, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1)
      (boundaryPrefix h v₀ hne₀ i) (physicalEmbedding h v hne a) =
    translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1)
      (physicalEmbedding h v hne (boundaryAddress h v hne i))
      (physicalEmbedding h v hne a)
  rw [boundaryPrefix_eq h v₀ hne₀ v hne i]

theorem boundaryRead_columns {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (r+1) → ℕ) :
    matrixProduct (boundaryRead h v hne) (columns (bands h v) D) =
      StarQuotient.star D := by
  change (boundaryRead h v hne * columns (bands h v) D :
      Matrix (Fin (r+1)) (Fin r) ℤ) = StarQuotient.star D
  ext i j
  simp only [Matrix.mul_apply, boundaryRead, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The actual translated star, inserted into the shared prefix. -/
def sharedColumns {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (r+1) → ℕ) :
    Matrix (Prefix ⌊h 0⌋₊) (Fin r) ℤ :=
  matrixProduct (inclusion h v hne)
    (matrixProduct (translation (profile h v hne) 1) (columns (bands h v) D))

/-- The same decoder recovers every original width and every depth profile. -/
theorem decoder_columns {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (r+1) → ℕ) :
    matrixProduct (decoder h v₀ hne₀) (sharedColumns h v hne D) =
      StarQuotient.star D := by
  have hinc : (decoder h v₀ hne₀ * inclusion h v hne :
      Matrix (Fin (r+1)) (Address (bands h v)) ℤ) =
      boundaryRead h v hne * translation (profile h v hne) (-1) :=
    decoder_inclusion h v₀ hne₀ v hne
  have hread : (boundaryRead h v hne * columns (bands h v) D :
      Matrix (Fin (r+1)) (Fin r) ℤ) = StarQuotient.star D :=
    boundaryRead_columns h v hne D
  change (decoder h v₀ hne₀ *
      (inclusion h v hne * (translation (profile h v hne) 1 *
        columns (bands h v) D)) : Matrix (Fin (r+1)) (Fin r) ℤ) =
    StarQuotient.star D
  rw [← Matrix.mul_assoc, hinc, Matrix.mul_assoc, physical_decode, hread]

def quotient {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    Matrix (Fin r) (Prefix ⌊h 0⌋₊) ℤ :=
  matrixProduct (StarQuotient.difference (r := r)) (decoder h v₀ hne₀)

theorem quotient_columns {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (r+1) → ℕ) :
    matrixProduct (quotient h v₀ hne₀) (sharedColumns h v hne D) =
      amplitudeQuotient D := by
  have hcols : (decoder h v₀ hne₀ * sharedColumns h v hne D :
      Matrix (Fin (r+1)) (Fin r) ℤ) = StarQuotient.star D :=
    decoder_columns h v₀ hne₀ v hne D
  have hstar : (StarQuotient.difference (r := r) * StarQuotient.star D :
      Matrix (Fin r) (Fin r) ℤ) = amplitudeQuotient D :=
    difference_star D
  change ((StarQuotient.difference (r := r) * decoder h v₀ hne₀) *
      sharedColumns h v hne D : Matrix (Fin r) (Fin r) ℤ) =
    amplitudeQuotient D
  rw [Matrix.mul_assoc, hcols, hstar]

/-- The literal original layer indicators, with no new coordinate rows. -/
def layers {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ) :
    Matrix (Address (bands h v)) (Fin (r+1)) ℤ :=
  fun a i => if a.1 = i then 1 else 0

theorem boundaryRead_layers {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    matrixProduct (boundaryRead h v hne) (layers h v) = 1 := by
  change (boundaryRead h v hne * layers h v :
    Matrix (Fin (r+1)) (Fin (r+1)) ℤ) = 1
  ext i j
  simp only [Matrix.mul_apply, boundaryRead, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- An integral section formed from the actual Hasse-translated layer
indicators at one fixed original width. -/
def layerSection {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    Matrix (Prefix ⌊h 0⌋₊) (Fin (r+1)) ℤ :=
  matrixProduct (inclusion h v₀ hne₀)
    (matrixProduct (translation (profile h v₀ hne₀) 1) (layers h v₀))

theorem decoder_section {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    matrixProduct (decoder h v₀ hne₀) (layerSection h v₀ hne₀) = 1 := by
  have hinc : (decoder h v₀ hne₀ * inclusion h v₀ hne₀ :
      Matrix (Fin (r+1)) (Address (bands h v₀)) ℤ) =
      boundaryRead h v₀ hne₀ * translation (profile h v₀ hne₀) (-1) :=
    decoder_inclusion h v₀ hne₀ v₀ hne₀
  have hlayers : (boundaryRead h v₀ hne₀ * layers h v₀ :
      Matrix (Fin (r+1)) (Fin (r+1)) ℤ) = 1 :=
    boundaryRead_layers h v₀ hne₀
  change (decoder h v₀ hne₀ *
      (inclusion h v₀ hne₀ * (translation (profile h v₀ hne₀) 1 * layers h v₀)) :
        Matrix (Fin (r+1)) (Fin (r+1)) ℤ) = 1
  rw [← Matrix.mul_assoc, hinc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (translation (profile h v₀ hne₀) (-1))
      (translation (profile h v₀ hne₀) 1),
    physical_inverse h v₀ hne₀, Matrix.one_mul, hlayers]

/-- The one shared decoder recovers the original layer section at every
admissible width, independently of the width used to define the decoder. -/
theorem decoder_common_section {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    matrixProduct (decoder h v₀ hne₀) (layerSection h v hne) = 1 := by
  rw [decoder_independent h v₀ hne₀ v hne]
  exact decoder_section h v hne

/-- A common map realizes every coefficient matrix on the original
layers, including the existing anchored matrices and rectangular stars.
The output uses exactly the supplied r+1 source columns. -/
theorem source_layer_realization {K I J : Type*} [CommRing K] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty)
    (Y : Matrix I (Fin (r+1)) K) (A : Matrix (Fin (r+1)) J K) :
    matrixProduct (matrixProduct Y ((decoder h v₀ hne₀).map (Int.castRingHom K)))
        (matrixProduct ((layerSection h v hne).map (Int.castRingHom K)) A) =
      matrixProduct Y A := by
  have hsection : (decoder h v₀ hne₀ * layerSection h v hne :
      Matrix (Fin (r+1)) (Fin (r+1)) ℤ) = 1 :=
    decoder_common_section h v₀ hne₀ v hne
  have hI : ((1 : Matrix (Fin (r+1)) (Fin (r+1)) ℤ).map (Int.castRingHom K)) =
      (1 : Matrix (Fin (r+1)) (Fin (r+1)) K) :=
    Matrix.map_one _ (map_zero (Int.castRingHom K)) (map_one (Int.castRingHom K))
  change ((Y * (decoder h v₀ hne₀).map (Int.castRingHom K)) *
      ((layerSection h v hne).map (Int.castRingHom K) * A) : Matrix I J K) = Y * A
  rw [Matrix.mul_assoc,
    ← Matrix.mul_assoc ((decoder h v₀ hne₀).map (Int.castRingHom K))
      ((layerSection h v hne).map (Int.castRingHom K)) A,
    ← Matrix.map_mul, hsection, hI, Matrix.one_mul]

/-- The integer section z ↦ (0,z) of the difference quotient. -/
def leafSection {r : ℕ} : Matrix (Fin (r+1)) (Fin r) ℤ :=
  fun i j => if i = j.succ then 1 else 0

theorem difference_leafSection {r : ℕ} :
    matrixProduct (StarQuotient.difference (r := r)) (leafSection (r := r)) = 1 := by
  change (StarQuotient.difference (r := r) * leafSection (r := r) :
    Matrix (Fin r) (Fin r) ℤ) = 1
  ext i j
  simp only [Matrix.mul_apply, leafSection, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst j
    simp [StarQuotient.difference]
  · simp only [StarQuotient.difference, Fin.succ_inj, Ne.symm hij, hij,
      Fin.succ_ne_zero, ite_false, sub_zero, Matrix.one_apply]

def quotientSection {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    Matrix (Prefix ⌊h 0⌋₊) (Fin r) ℤ :=
  matrixProduct (layerSection h v₀ hne₀) (leafSection (r := r))

/-- The common shared-address quotient is integrally split. This does
not assert that its restriction to a depth star is unimodular. -/
theorem quotient_section {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    matrixProduct (quotient h v₀ hne₀) (quotientSection h v₀ hne₀) = 1 := by
  have hsection : (decoder h v₀ hne₀ * layerSection h v₀ hne₀ :
      Matrix (Fin (r+1)) (Fin (r+1)) ℤ) = 1 :=
    decoder_section h v₀ hne₀
  have hleaf : (StarQuotient.difference (r := r) * leafSection (r := r) :
      Matrix (Fin r) (Fin r) ℤ) = 1 :=
    difference_leafSection
  change ((StarQuotient.difference (r := r) * decoder h v₀ hne₀) *
      (layerSection h v₀ hne₀ * leafSection (r := r)) :
        Matrix (Fin r) (Fin r) ℤ) = 1
  rw [Matrix.mul_assoc,
    ← Matrix.mul_assoc (decoder h v₀ hne₀) (layerSection h v₀ hne₀),
    hsection, Matrix.one_mul, hleaf]

theorem quotient_surjective {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    Function.Surjective (quotient h v₀ hne₀).mulVec := by
  have hsection : (quotient h v₀ hne₀ * quotientSection h v₀ hne₀ :
      Matrix (Fin r) (Fin r) ℤ) = 1 :=
    quotient_section h v₀ hne₀
  intro z
  refine ⟨(quotientSection h v₀ hne₀).mulVec z, ?_⟩
  rw [Matrix.mulVec_mulVec, hsection, Matrix.one_mulVec]

/-- A single source map on the shared prefix realizes every original
width. Repeated widths have the same image, not additional source rank. -/
theorem source_realization {K I : Type*} [CommRing K] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (r+1) → ℕ)
    (Y : Matrix I (Fin r) K) :
    matrixProduct (matrixProduct Y ((quotient h v₀ hne₀).map (Int.castRingHom K)))
        ((sharedColumns h v hne D).map (Int.castRingHom K)) =
      matrixProduct Y ((amplitudeQuotient D).map (Int.castRingHom K)) := by
  have hcols : (quotient h v₀ hne₀ * sharedColumns h v hne D :
      Matrix (Fin r) (Fin r) ℤ) = amplitudeQuotient D :=
    quotient_columns h v₀ hne₀ v hne D
  change ((Y * (quotient h v₀ hne₀).map (Int.castRingHom K)) *
      (sharedColumns h v hne D).map (Int.castRingHom K) : Matrix I (Fin r) K) =
    Y * (amplitudeQuotient D).map (Int.castRingHom K)
  rw [Matrix.mul_assoc, ← Matrix.map_mul, hcols]

/-- Obtain the full-prefix entry bound from the existing actual physical
theorem, applied to the single original interval (0,U]. -/
private theorem prefix_inverse_entry_cap {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (i j : Prefix ⌊h 0⌋₊) :
    |translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1) i j| ≤
      (⌊h 0⌋₊ : ℤ) := by
  have hu : 0 < ⌊h 0⌋₊ := by
    simpa only [boundaryPrefix_val] using
      (Finset.mem_Ioc.mp (boundaryPrefix h v₀ hne₀ 0).property).1
  let a : Fin 1 → ℝ := fun _ => h 0
  have ha : ∀ k, (bands a 0 k).Nonempty := by
    intro k
    have hk : k = Fin.last 0 := by
      apply Fin.ext
      have hklt : k.val < 1 := k.isLt
      change k.val = 0
      omega
    rw [hk, bands, Fin.lastCases_last]
    simpa [a] using
      (show (Finset.Ioc 0 ⌊h 0⌋₊).Nonempty from
        ⟨⌊h 0⌋₊, Finset.mem_Ioc.mpr ⟨hu, le_rfl⟩⟩)
  obtain ⟨b, hb⟩ := (physicalEmbedding_range a 0 ha i).2
    (by simpa using (Finset.mem_Ioc.mp i.property).1)
  obtain ⟨c, hc⟩ := (physicalEmbedding_range a 0 ha j).2
    (by simpa using (Finset.mem_Ioc.mp j.property).1)
  have H := (physical_entry_cap a 0 ha b c).2
  change |translation (factorizationProfile (Finset.Ioc 0 ⌊h 0⌋₊)) (-1)
      (physicalEmbedding a 0 ha b) (physicalEmbedding a 0 ha c)| ≤
    (⌊h 0⌋₊ : ℤ) at H
  simpa only [hb, hc] using H

theorem decoder_entry_cap {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (i : Fin (r+1))
    (k : Prefix ⌊h 0⌋₊) :
    |decoder h v₀ hne₀ i k| ≤ (⌊h 0⌋₊ : ℤ) :=
  prefix_inverse_entry_cap h v₀ hne₀ (boundaryPrefix h v₀ hne₀ i) k

theorem quotient_apply {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (i : Fin r)
    (k : Prefix ⌊h 0⌋₊) :
    quotient h v₀ hne₀ i k =
      decoder h v₀ hne₀ i.succ k - decoder h v₀ hne₀ 0 k := by
  change (StarQuotient.difference (r := r) * decoder h v₀ hne₀ :
      Matrix (Fin r) (Prefix ⌊h 0⌋₊) ℤ) i k =
    decoder h v₀ hne₀ i.succ k - decoder h v₀ hne₀ 0 k
  simp only [Matrix.mul_apply, StarQuotient.difference, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem quotient_entry_cap {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (i : Fin r)
    (k : Prefix ⌊h 0⌋₊) :
    |quotient h v₀ hne₀ i k| ≤ 2 * (⌊h 0⌋₊ : ℤ) := by
  rw [quotient_apply, sub_eq_add_neg]
  calc
    _ ≤ |decoder h v₀ hne₀ i.succ k| + |-decoder h v₀ hne₀ 0 k| := abs_add_le _ _
    _ = |decoder h v₀ hne₀ i.succ k| + |decoder h v₀ hne₀ 0 k| := by rw [abs_neg]
    _ ≤ (⌊h 0⌋₊ : ℤ) + (⌊h 0⌋₊ : ℤ) :=
      add_le_add (decoder_entry_cap h v₀ hne₀ i.succ k)
        (decoder_entry_cap h v₀ hne₀ 0 k)
    _ = _ := by ring

private theorem rectangular_energy {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ i j, |B i j| ≤ C) (z : J → ℝ) :
    (∑ i, (B.mulVec z i)^2) ≤
      (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * C^2 * ∑ j, (z j)^2 := by
  have hsq (i : I) (j : J) : (B i j)^2 ≤ C^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (B i j)) hC).2 (hB i j)
  have row (i : I) : (B.mulVec z i)^2 ≤
      (Fintype.card J : ℝ) * C^2 * ∑ j, (z j)^2 := by
    change (∑ j, B i j * z j)^2 ≤ _
    calc
      _ ≤ (∑ j, (B i j)^2) * ∑ j, (z j)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) z
      _ ≤ (∑ _j : J, C^2) * ∑ j, (z j)^2 :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun j _ => hsq i j) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ ∑ _i : I, (Fintype.card J : ℝ) * C^2 * ∑ j, (z j)^2 :=
      Finset.sum_le_sum fun i _ => row i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Actual shared counting-metric energy. There is no factor counting
the number of repeated original widths. -/
theorem decoder_energy {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (z : Prefix ⌊h 0⌋₊ → ℝ) :
    (∑ i, (((decoder h v₀ hne₀).map (Int.castRingHom ℝ)).mulVec z i)^2) ≤
      ((r+1 : ℕ) : ℝ) * (⌊h 0⌋₊ : ℝ)^3 * ∑ k, (z k)^2 := by
  let L := (decoder h v₀ hne₀).map (Int.castRingHom ℝ)
  have hL (i : Fin (r+1)) (k : Prefix ⌊h 0⌋₊) : |L i k| ≤ (⌊h 0⌋₊ : ℝ) := by
    change |(decoder h v₀ hne₀ i k : ℝ)| ≤ (⌊h 0⌋₊ : ℝ)
    exact_mod_cast decoder_entry_cap h v₀ hne₀ i k
  have hc : Fintype.card (Prefix ⌊h 0⌋₊) = ⌊h 0⌋₊ := by
    simp [Prefix, Nat.card_Ioc]
  calc
    _ ≤ (Fintype.card (Fin (r+1)) : ℝ) *
        (Fintype.card (Prefix ⌊h 0⌋₊) : ℝ) * (⌊h 0⌋₊ : ℝ)^2 * ∑ k, (z k)^2 :=
      rectangular_energy L _ (Nat.cast_nonneg _) hL z
    _ = _ := by rw [Fintype.card_fin, hc]; ring

theorem quotient_energy {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (z : Prefix ⌊h 0⌋₊ → ℝ) :
    (∑ i, (((quotient h v₀ hne₀).map (Int.castRingHom ℝ)).mulVec z i)^2) ≤
      4 * (r : ℝ) * (⌊h 0⌋₊ : ℝ)^3 * ∑ k, (z k)^2 := by
  let Q := (quotient h v₀ hne₀).map (Int.castRingHom ℝ)
  have hQ (i : Fin r) (k : Prefix ⌊h 0⌋₊) : |Q i k| ≤ 2 * (⌊h 0⌋₊ : ℝ) := by
    change |(quotient h v₀ hne₀ i k : ℝ)| ≤ 2 * (⌊h 0⌋₊ : ℝ)
    exact_mod_cast quotient_entry_cap h v₀ hne₀ i k
  have hc : Fintype.card (Prefix ⌊h 0⌋₊) = ⌊h 0⌋₊ := by
    simp [Prefix, Nat.card_Ioc]
  calc
    _ ≤ (Fintype.card (Fin r) : ℝ) * (Fintype.card (Prefix ⌊h 0⌋₊) : ℝ) *
        (2 * (⌊h 0⌋₊ : ℝ))^2 * ∑ k, (z k)^2 :=
      rectangular_energy Q _ (by positivity) hQ z
    _ = _ := by rw [Fintype.card_fin, hc]; ring

/-- The original four-part NNS Gram on the realized shared-address
columns has the already paid signed relative-volume error. -/
theorem shared_relative_price {I : Type*} [Fintype I] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D E : Fin (r+1) → ℕ)
    (hD : ∀ i, 0 < D i) (hE : ∀ i, 0 < E i)
    (Y : Matrix I (Fin r) ℝ) (hY : (WheelNNS.coDiv Y).det ≠ 0)
    (m : ℝ) (hm : 0 < m) (hmin : ∀ i, m ≤ ((bands h v i).card : ℝ)) :
    let F := matrixProduct Y ((quotient h v₀ hne₀).map (Int.castRingHom ℝ))
    |(Real.log (WheelNNS.coDiv
        (matrixProduct F ((sharedColumns h v hne D).map (Int.castRingHom ℝ)))).det / 2 -
      Real.log (WheelNNS.coDiv
        (matrixProduct F ((sharedColumns h v hne E).map (Int.castRingHom ℝ)))).det / 2) -
      (logVolume (bands h v) D - logVolume (bands h v) E)| ≤
      (Real.log (∑ i, ((bands h v i).card : ℝ)) - Real.log m) / 2 := by
  dsimp only
  rw [source_realization h v₀ hne₀ v hne D Y,
    source_realization h v₀ hne₀ v hne E Y]
  exact StarQuotient.realized_relative_price (bands h v) hne D E hD hE Y hY m hm hmin

end RHLean.Analysis.AlpogeThin.SlotProjector.SharedBoundaryQuotient
