import «research.NativePrimitiveSectionContent»
import «research.NativePairedPositiveProfile»

/-!
# Actual observed capacity graphs and their fixed native comparison pairing

The selected graph has the original star rank r in the original doubled
physical rows. The fixed root-deletion pairing reads the E-sector leaf
product exactly. Its full marked exterior-minor ideal is the unit ideal.
The saturation, selected-place and complete-population deductions are
separate paper statements; no final signed quantitative bound is asserted.
Hosted verification only; no local Lean execution.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open RHLean.Geometry.NativePrimeExponentJet

namespace RHLean.Analysis.AlpogeThin.SlotProjector.CapacityGraphPairing

open StarQuotient (matrixProduct)
open SharedBoundaryQuotient
open PrimitiveSectionContent

/-- The existing root-and-leaf star with arbitrary coefficient amplitudes. -/
def amplitudeStar {R : Type*} [CommRing R] {r : ℕ}
    (a : Fin (r+1) → R) : Matrix (Fin (r+1)) (Fin r) R :=
  fun i j => (if i=j.succ then a j.succ else 0) - (if i=0 then a 0 else 0)

theorem amplitudeStar_nat {r : ℕ} (D : Fin (r+1) → ℕ) :
    amplitudeStar (fun i => (D i : ℂ)) =
      (StarQuotient.star D).map (Int.castRingHom ℂ) := by
  ext i j
  by_cases hi : i = j.succ
  · subst i
    simp [amplitudeStar, StarQuotient.star, starColumn]
  · by_cases h0 : i = 0
    · subst i
      simp [amplitudeStar, StarQuotient.star, starColumn, (Fin.succ_ne_zero j).symm]
    · simp [amplitudeStar, StarQuotient.star, starColumn, hi, h0]

/-- Deleting the fixed root reads the original leaf amplitudes. -/
theorem amplitudeStar_leaf {R : Type*} [CommRing R] {r : ℕ}
    (a : Fin (r+1) → R) :
    (amplitudeStar a).submatrix Fin.succ id =
      Matrix.diagonal (fun i : Fin r => a i.succ) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [amplitudeStar, Matrix.diagonal]
  · simp [amplitudeStar, Matrix.diagonal, hij]

/-- Half-sum/half-difference columns in the original two observed sectors. -/
def observedFrame {I C : Type*} (A B : Matrix I C ℂ) :
    Matrix (I ⊕ I) C ℂ :=
  fun s j => Sum.elim (fun i => (A i j+B i j)/2)
    (fun i => (A i j-B i j)/2) s

/-- The native graph is the fixed row-flip and column-difference extraction
from the four actual observed column blocks. The common M cancels. -/
theorem observedFrame_from_fourChannels {I C : Type*}
    (M A B : Matrix I C ℝ) :
    observedFrame (A.map Complex.ofReal) (B.map Complex.ofReal) =
      (fun s j => Complex.ofReal
        (((Sum.elim (fun _ : I => (1 : ℝ)) (fun _ : I => (-1 : ℝ)) s) *
            (SignSchurHandoff.observations M A s (Sum.inl j) -
             SignSchurHandoff.observations M A s (Sum.inr j)) +
            (SignSchurHandoff.observations M B s (Sum.inl j) -
             SignSchurHandoff.observations M B s (Sum.inr j))) / 2)) := by
  ext s j
  cases s <;>
    simp [observedFrame, SignSchurHandoff.observations, Matrix.fromBlocks] <;>
    ring

/-- The fixed difference of the two physical decoder slots. -/
def differenceDecoder {R I K : Type*} [CommRing R]
    (L : Matrix K I R) : Matrix K (I ⊕ I) R :=
  fun k s => Sum.elim (fun i => L k i) (fun i => -L k i) s

/-- A section in the first existing physical sector. -/
def firstSection {R I K : Type*} [CommRing R]
    (J : Matrix I K R) : Matrix (I ⊕ I) K R :=
  fun s k => Sum.elim (fun i => J i k) (fun _ => 0) s

theorem differenceDecoder_split {R I K : Type*} [CommRing R]
    [Fintype I] [Fintype K] [DecidableEq K]
    (L : Matrix K I R) (J : Matrix I K R)
    (hs : matrixProduct L J = 1) :
    matrixProduct (differenceDecoder L) (firstSection J) = 1 := by
  calc
    _ = matrixProduct L J := by
      ext k l
      change (∑ s : I ⊕ I, differenceDecoder L k s * firstSection J s l) =
        ∑ i : I, L k i * J i l
      rw [Fintype.sum_sum_type]
      simp only [differenceDecoder, firstSection, Sum.elim_inl, Sum.elim_inr,
        mul_zero, Finset.sum_const_zero, add_zero]
    _ = 1 := hs

theorem differenceDecoder_observedFrame {I K C : Type*} [Fintype I]
    (L : Matrix K I ℂ) (A B : Matrix I C ℂ) :
    matrixProduct (differenceDecoder L) (observedFrame A B) =
      matrixProduct L B := by
  ext k j
  change (∑ s : I ⊕ I, differenceDecoder L k s * observedFrame A B s j) =
    ∑ i : I, L k i * B i j
  rw [Fintype.sum_sum_type]
  simp only [differenceDecoder, observedFrame, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual common Hasse decoder, with its original root row deleted. -/
def nativeDecoder (R : Type*) [CommRing R] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :
    Matrix (Fin r) (PhysicalJet.Prefix ⌊h 0⌋₊ ⊕ PhysicalJet.Prefix ⌊h 0⌋₊) R :=
  differenceDecoder
    (((decoder h v₀ hne₀).map (Int.castRingHom R)).submatrix Fin.succ id)

def nativeSection (R : Type*) [CommRing R] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    Matrix (PhysicalJet.Prefix ⌊h 0⌋₊ ⊕ PhysicalJet.Prefix ⌊h 0⌋₊) (Fin r) R :=
  firstSection
    (((layerSection h v hne).map (Int.castRingHom R)).submatrix id Fin.succ)

theorem native_decoder_section (R : Type*) [CommRing R] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    matrixProduct (nativeDecoder R h v₀ hne₀) (nativeSection R h v hne) = 1 := by
  unfold nativeDecoder nativeSection
  apply differenceDecoder_split
  let L0 := (decoder h v₀ hne₀).map (Int.castRingHom R)
  let J0 := (layerSection h v hne).map (Int.castRingHom R)
  have hs : (L0 * J0 : Matrix (Fin (r+1)) (Fin (r+1)) R) = 1 :=
    decoder_section_map h v₀ hne₀ v hne
  change (L0 * J0).submatrix Fin.succ Fin.succ = (1 : Matrix (Fin r) (Fin r) R)
  rw [hs]
  ext i j
  simp [Matrix.one_apply]

/-- The two original star profiles in the actual observed physical rows. -/
def nativeObservedGraph {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (a b : Fin (r+1) → ℂ) :
    Matrix (PhysicalJet.Prefix ⌊h 0⌋₊ ⊕ PhysicalJet.Prefix ⌊h 0⌋₊) (Fin r) ℂ :=
  observedFrame
    (matrixProduct ((layerSection h v hne).map (Int.castRingHom ℂ)) (amplitudeStar a))
    (matrixProduct ((layerSection h v hne).map (Int.castRingHom ℂ)) (amplitudeStar b))

theorem native_graph_decode {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (a b : Fin (r+1) → ℂ) :
    matrixProduct (nativeDecoder ℂ h v₀ hne₀)
      (nativeObservedGraph h v hne a b) =
      Matrix.diagonal (fun i : Fin r => b i.succ) := by
  let L0 := (decoder h v₀ hne₀).map (Int.castRingHom ℂ)
  let J0 := (layerSection h v hne).map (Int.castRingHom ℂ)
  have hs : (L0 * J0 : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) = 1 :=
    decoder_section_map h v₀ hne₀ v hne
  have hb : matrixProduct L0 (matrixProduct J0 (amplitudeStar b)) = amplitudeStar b := by
    change (L0 * (J0 * amplitudeStar b) : Matrix (Fin (r+1)) (Fin r) ℂ) = _
    rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  change matrixProduct (differenceDecoder (L0.submatrix Fin.succ id))
    (observedFrame (matrixProduct J0 (amplitudeStar a))
      (matrixProduct J0 (amplitudeStar b))) = _
  rw [differenceDecoder_observedFrame]
  calc
    _ = (matrixProduct L0 (matrixProduct J0 (amplitudeStar b))).submatrix Fin.succ id := rfl
    _ = (amplitudeStar b).submatrix Fin.succ id := by rw [hb]
    _ = _ := amplitudeStar_leaf b

def nativePairing (R : Type*) [CommRing R] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) :=
  matrixProduct (nativeDecoder R h v₀ hne₀).transpose (nativeDecoder R h v₀ hne₀)

theorem minorIdeal_identity_top {R : Type*} [CommRing R] (n : ℕ) :
    minorIdeal n (1 : Matrix (Fin n) (Fin n) R) = ⊤ := by
  apply top_unique
  intro z _
  have hone : (1 : R) ∈ minorIdeal n (1 : Matrix (Fin n) (Fin n) R) := by
    apply Ideal.subset_span
    refine ⟨(id, id), ?_⟩
    simp
  simpa using (minorIdeal n (1 : Matrix (Fin n) (Fin n) R)).mul_mem_left z hone

theorem native_pairing_minorIdeal_top (R : Type*) [CommRing R] {r : ℕ}
    (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) :
    minorIdeal r (nativePairing R h v₀ hne₀) = ⊤ := by
  have he := pairing_minorIdeal_split r (nativeDecoder R h v₀ hne₀)
    (nativeSection R h v hne) (native_decoder_section R h v₀ hne₀ v hne)
    (1 : Matrix (Fin r) (Fin r) R)
  change minorIdeal r
    (((nativeDecoder R h v₀ hne₀).transpose * (1 : Matrix (Fin r) (Fin r) R)) *
      nativeDecoder R h v₀ hne₀) = minorIdeal r (1 : Matrix (Fin r) (Fin r) R) at he
  rw [Matrix.mul_one] at he
  exact he.trans (minorIdeal_identity_top (R := R) r)

/-- The determinant of an actual bilinear comparison on a selected frame. -/
def pairingDet {R I : Type*} [CommRing R] [Fintype I] {r : ℕ}
    (P : Matrix I I R) (F : Matrix I (Fin r) R) : R :=
  (matrixProduct (matrixProduct F.transpose P) F).det

theorem pairingDet_decoder {R I : Type*} [CommRing R] [Fintype I] {r : ℕ}
    (Q : Matrix (Fin r) I R) (F : Matrix I (Fin r) R) :
    pairingDet (matrixProduct Q.transpose Q) F = (matrixProduct Q F).det ^ 2 := by
  unfold pairingDet
  have he : matrixProduct (matrixProduct F.transpose (matrixProduct Q.transpose Q)) F =
      matrixProduct (matrixProduct Q F).transpose (matrixProduct Q F) := by
    change (F.transpose * (Q.transpose * Q)) * F = (Q * F).transpose * (Q * F)
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [he]
  change ((Q * F).transpose * (Q * F) : Matrix (Fin r) (Fin r) R).det = (Q * F).det ^ 2
  rw [Matrix.det_mul, Matrix.det_transpose]
  ring

theorem native_pairing_det {r : ℕ} (h : Fin (r+1) → ℝ) (v₀ : ℝ)
    (hne₀ : ∀ i, (bands h v₀ i).Nonempty) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (a b : Fin (r+1) → ℂ) :
    pairingDet (nativePairing ℂ h v₀ hne₀) (nativeObservedGraph h v hne a b) =
      (∏ i : Fin r, b i.succ) ^ 2 := by
  rw [nativePairing, pairingDet_decoder, native_graph_decode, Matrix.det_diagonal]

/-- The E-sector uses pairedDepth beta alpha. Its selected norm retains
both original exponents as a ratio, without taking a positive part. -/
theorem pairedDepth_product_ratio_norm {K : Type*} [NormedField K] {r : ℕ}
    (N a b : Fin (r+1) → K) (alpha beta : Fin (r+1) → ℕ)
    (hp : ∀ i, a i * b i = N i ^ 2) (ha : ∀ i, ‖a i‖ = 1)
    (hcap : ∀ i, beta i ≤ 2 * alpha i) :
    ‖((∏ i : Fin r, RHLean.Analysis.NativePositiveTwist.pairedDepth
        (N i.succ) (a i.succ) (b i.succ) (beta i.succ) (alpha i.succ)) /
        (∏ i : Fin r, N i.succ ^ alpha i.succ)) ^ 2‖ =
      ((∏ i : Fin r, ‖N i.succ‖ ^ beta i.succ) /
        (∏ i : Fin r, ‖N i.succ‖ ^ alpha i.succ)) ^ 2 := by
  have hn : ‖∏ i : Fin r, RHLean.Analysis.NativePositiveTwist.pairedDepth
        (N i.succ) (a i.succ) (b i.succ) (beta i.succ) (alpha i.succ)‖ =
      ∏ i : Fin r, ‖N i.succ‖ ^ beta i.succ := by
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact RHLean.Analysis.NativePositiveTwist.pairedDepth_selected_norm
      (N i.succ) (a i.succ) (b i.succ) (beta i.succ) (alpha i.succ)
      (hp i.succ) (ha i.succ) (hcap i.succ)
  rw [norm_pow, norm_div, hn, norm_prod]
  simp only [norm_pow]

/-- Finite native family: baseline or one original served owner and one root. -/
abbrev CapacityTwist (P : Finset ℕ) := Option (↥P × Bool)

def capacityRoot (p : ℕ) (s : Bool) : ℂ :=
  if s then (RHLean.Analysis.NativePositiveTwist.upper p : ℂ)
  else (RHLean.Analysis.NativePositiveTwist.lower p : ℂ)

/-- The original profile away from the selected owner; the checked polynomial
capacity fit at that owner. old is the untwisted exponent. -/
def selectedProfile {r : ℕ} (P : Finset ℕ) (p : Fin (r+1) → ℕ)
    (old new : Fin (r+1) → ℕ) (θ : CapacityTwist P) : Fin (r+1) → ℂ :=
  fun i => match θ with
  | none => (p i : ℂ) ^ old i
  | some (q,s) =>
      if p i = q.val then
        RHLean.Analysis.NativePositiveTwist.pairedDepth (p i : ℂ)
          (capacityRoot (p i) s) (capacityRoot (p i) (!s)) (new i) (old i)
      else (p i : ℂ) ^ old i

def selectedNativeGraph {r : ℕ} (P : Finset ℕ) (p : Fin (r+1) → ℕ)
    (alpha beta : Fin (r+1) → ℕ) (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (θ : CapacityTwist P) :=
  nativeObservedGraph h v hne
    (selectedProfile P p beta alpha θ) (selectedProfile P p alpha beta θ)

@[simp] theorem selectedNativeGraph_baseline {r : ℕ}
    (P : Finset ℕ) (p : Fin (r+1) → ℕ) (alpha beta : Fin (r+1) → ℕ)
    (h : Fin (r+1) → ℝ) (v : ℝ) (hne : ∀ i, (bands h v i).Nonempty) :
    selectedNativeGraph P p alpha beta h v hne none =
      nativeObservedGraph h v hne
        (fun i => (p i : ℂ) ^ beta i) (fun i => (p i : ℂ) ^ alpha i) := rfl

theorem selectedNativeGraph_pairing_det {r : ℕ}
    (P : Finset ℕ) (p : Fin (r+1) → ℕ) (alpha beta : Fin (r+1) → ℕ)
    (h : Fin (r+1) → ℝ) (v₀ : ℝ) (hne₀ : ∀ i, (bands h v₀ i).Nonempty)
    (v : ℝ) (hne : ∀ i, (bands h v i).Nonempty) (θ : CapacityTwist P) :
    pairingDet (nativePairing ℂ h v₀ hne₀)
      (selectedNativeGraph P p alpha beta h v hne θ) =
      (∏ i : Fin r, selectedProfile P p alpha beta θ i.succ) ^ 2 :=
  native_pairing_det h v₀ hne₀ v hne
    (selectedProfile P p beta alpha θ) (selectedProfile P p alpha beta θ)

theorem capacityRoot_integral (p : ℕ) (s : Bool) :
    IsIntegral ℤ (capacityRoot p s) := by
  cases s with
  | false => simpa [capacityRoot] using (RHLean.Analysis.NativePositiveTwist.root_integral p).2
  | true => simpa [capacityRoot] using (RHLean.Analysis.NativePositiveTwist.root_integral p).1

theorem capacityDepth_integral (p old new : ℕ) (s : Bool) :
    IsIntegral ℤ (RHLean.Analysis.NativePositiveTwist.pairedDepth (p : ℂ)
      (capacityRoot p s) (capacityRoot p (!s)) new old) := by
  unfold RHLean.Analysis.NativePositiveTwist.pairedDepth
  split_ifs
  · exact ((isIntegral_natCast p).pow _).mul ((capacityRoot_integral p s).pow _)
  · exact ((isIntegral_natCast p).pow _).mul ((capacityRoot_integral p (!s)).pow _)

theorem selectedProfile_integral {r : ℕ} (P : Finset ℕ)
    (p : Fin (r+1) → ℕ) (old new : Fin (r+1) → ℕ)
    (θ : CapacityTwist P) (i : Fin (r+1)) :
    IsIntegral ℤ (selectedProfile P p old new θ i) := by
  cases θ with
  | none =>
      simpa [selectedProfile] using (isIntegral_natCast (p i) :
        IsIntegral ℤ (p i : ℂ)).pow (old i)
  | some z =>
      rcases z with ⟨q,s⟩
      simp only [selectedProfile]
      split_ifs
      · exact capacityDepth_integral (p i) (old i) (new i) s
      · exact (isIntegral_natCast (p i)).pow (old i)

/-- Every finite identification admits an actual root in the finite family
that is a unit at the selected owner. -/
theorem exists_unit_capacityRoot {K : Type*} [NormedField K] [IsUltrametricDist K]
    (ι : ℂ →+* K) (p : ℕ) : ∃ s : Bool, ‖ι (capacityRoot p s)‖ = 1 := by
  have hsC : (RHLean.Analysis.NativePositiveTwist.upper p : ℂ) +
      (RHLean.Analysis.NativePositiveTwist.lower p : ℂ) = 2 * (p : ℂ) + 1 := by
    exact_mod_cast RHLean.Analysis.NativePositiveTwist.root_sum p
  have hpC : (RHLean.Analysis.NativePositiveTwist.upper p : ℂ) *
      (RHLean.Analysis.NativePositiveTwist.lower p : ℂ) = (p : ℂ) ^ 2 := by
    exact_mod_cast RHLean.Analysis.NativePositiveTwist.root_product p
  have hs : ι (RHLean.Analysis.NativePositiveTwist.upper p : ℂ) +
      ι (RHLean.Analysis.NativePositiveTwist.lower p : ℂ) = 2 * ι (p : ℂ) + 1 := by
    rw [two_mul] at hsC ⊢
    simpa only [map_add, map_one] using congrArg ι hsC
  have hp : ι (RHLean.Analysis.NativePositiveTwist.upper p : ℂ) *
      ι (RHLean.Analysis.NativePositiveTwist.lower p : ℂ) = (ι (p : ℂ)) ^ 2 := by
    simpa using congrArg ι hpC
  have hN : ‖ι (p : ℂ)‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one K p
  rcases (RHLean.Analysis.NativePositiveTwist.unit_root
    (ι (RHLean.Analysis.NativePositiveTwist.upper p : ℂ))
    (ι (RHLean.Analysis.NativePositiveTwist.lower p : ℂ))
    (ι (p : ℂ)) hs hp hN).2.2 with hu | hu
  · exact ⟨true, by simpa [capacityRoot] using hu⟩
  · exact ⟨false, by simpa [capacityRoot] using hu⟩

end RHLean.Analysis.AlpogeThin.SlotProjector.CapacityGraphPairing
