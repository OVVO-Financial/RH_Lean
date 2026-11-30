import «research.NativePhysicalJetTransport»

/-!
# Integral retraction on the original physical Hasse range

Select an existing address of greatest required clearing degree in every
nonempty layer. Copying that address through its layer is an integral
idempotent. Conjugating by the actual Hasse translation gives a retraction
onto the common physical layer range. It fixes every original retained
depth frame, preserves monotone degree clearing, and has an independently
bounded real norm. Its transpose preserves the retained coefficient table.

This is an oblique retraction, not the orthogonal Gram projector. The
qualified arithmetic test condition and the independent signed estimate
are not consequences of these finite statements.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open RHLean.Geometry.NativePrimeExponentJet

namespace RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalIntegralRetraction

section Layer

variable {r : ℕ} (S : Fin (r+1) → Finset ℕ)
  (hS : ∀ i, (S i).Nonempty) (g : Fin (r+1) → ℕ → ℕ)

/-- An attained degree maximum at an existing address of each layer. -/
def maxAddress (i : Fin (r+1)) : Address S :=
  ⟨i, ⟨(Finset.exists_mem_eq_sup (S i) (hS i) (g i)).choose,
    (Finset.exists_mem_eq_sup (S i) (hS i) (g i)).choose_spec.1⟩⟩

@[simp] theorem maxAddress_layer (i : Fin (r+1)) :
    (maxAddress S hS g i).1 = i := rfl

theorem le_maxAddress (a : Address S) :
    g a.1 a.2.val ≤ g a.1 (maxAddress S hS g a.1).2.val := by
  exact (Finset.le_sup a.2.property).trans_eq
    (Finset.exists_mem_eq_sup (S a.1) (hS a.1) (g a.1)).choose_spec.2

/-- Every output address remains present; only its value is copied. -/
def copyMax {K : Type*} (z : Address S → K) : Address S → K :=
  fun a => z (maxAddress S hS g a.1)

@[simp] theorem copyMax_idempotent {K : Type*} (z : Address S → K) :
    copyMax S hS g (copyMax S hS g z) = copyMax S hS g z := rfl

@[simp] theorem copyMax_layer {K : Type*} (z : Fin (r+1) → K) :
    copyMax S hS g (fun a : Address S => z a.1) = fun a => z a.1 := rfl

def copyMatrix : Matrix (Address S) (Address S) ℤ :=
  fun a b => if b = maxAddress S hS g a.1 then 1 else 0

theorem copyMatrix_mulVec (z : Address S → ℤ) :
    (copyMatrix S hS g).mulVec z = copyMax S hS g z := by
  funext a
  simp [copyMatrix, Matrix.mulVec, dotProduct, copyMax, ite_mul]

theorem copyMatrix_map_mulVec {K : Type*} [Ring K] (z : Address S → K) :
    ((copyMatrix S hS g).map (Int.castRingHom K)).mulVec z =
      copyMax S hS g z := by
  funext a
  simp [copyMatrix, Matrix.mulVec, dotProduct, copyMax, ite_mul]

theorem copyMatrix_idempotent :
    copyMatrix S hS g * copyMatrix S hS g = copyMatrix S hS g := by
  ext a b
  change ((copyMatrix S hS g).mulVec (fun k => copyMatrix S hS g k b)) a = _
  rw [copyMatrix_mulVec]
  rfl

/-- The same retraction fixes all depth profiles, including rank zero. -/
theorem copyMatrix_columns (D : Fin (r+1) → ℕ) :
    copyMatrix S hS g * columns S D = columns S D := by
  ext a j
  change ((copyMatrix S hS g).mulVec (fun k => columns S D k j)) a = _
  rw [copyMatrix_mulVec]
  rfl

/-- The original, nonconstant coordinate-wise degree-clearing lattice. -/
def DegreeCleared (N : ℤ) (z : Address S → ℤ) : Prop :=
  ∀ a, N ^ (g a.1 a.2.val) ∣ z a

theorem copyMax_cleared (N : ℤ) (z : Address S → ℤ)
    (hz : DegreeCleared S g N z) :
    DegreeCleared S g N (copyMax S hS g z) := by
  intro a
  exact (pow_dvd_pow N (le_maxAddress S hS g a)).trans
    (hz (maxAddress S hS g a.1))

/-- A direct counting-measure bound; no artificial norm is assigned. -/
theorem copyMax_energy (z : Address S → ℝ) :
    (∑ a, (copyMax S hS g z a)^2) ≤
      (Fintype.card (Address S) : ℝ) * ∑ a, (z a)^2 := by
  calc
    _ ≤ ∑ _a : Address S, ∑ b : Address S, (z b)^2 := by
      apply Finset.sum_le_sum
      intro a _
      exact Finset.single_le_sum (fun b _ => sq_nonneg (z b))
        (Finset.mem_univ (maxAddress S hS g a.1))
    _ = _ := by simp

end Layer

/-- Monotone diagonal clearing is preserved by the actual triangular
Hasse translation. The inverse uses the same support and argument. -/
theorem translation_cleared {I σ : Type} [Fintype I] [Fintype σ]
    (e : I → σ →₀ ℕ) (g : I → ℕ)
    (hg : ∀ a b, e a ≤ e b → g a ≤ g b) (N s : ℤ) (z : I → ℤ)
    (hz : ∀ a, N^(g a) ∣ z a) :
    ∀ a, N^(g a) ∣ (translation e s).mulVec z a := by
  intro a
  change N^(g a) ∣ ∑ b, translation e s a b * z b
  apply Finset.dvd_sum
  intro b _
  by_cases hab : e a ≤ e b
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow N (hg a b hab)).trans (hz b)) _
  · rw [entry_zero_of_not_le e s hab, zero_mul]
    exact dvd_zero _

section Physical

variable {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
  (hne : ∀ i, (bands h v i).Nonempty)
  (g : Fin (r+1) → ℕ → ℕ)

/-- The common integral retraction, on every original address. -/
def retraction : Matrix (Address (bands h v)) (Address (bands h v)) ℤ :=
  translation (PhysicalJet.profile h v hne) 1 * copyMatrix (bands h v) hne g *
    translation (PhysicalJet.profile h v hne) (-1)

theorem retraction_mulVec (z : Address (bands h v) → ℤ) :
    (retraction h v hne g).mulVec z =
      (translation (PhysicalJet.profile h v hne) 1).mulVec
        (copyMax (bands h v) hne g
          ((translation (PhysicalJet.profile h v hne) (-1)).mulVec z)) := by
  simp only [retraction, ← Matrix.mulVec_mulVec, copyMatrix_mulVec]

theorem retraction_map_mulVec {K : Type*} [Ring K]
    (z : Address (bands h v) → K) :
    ((retraction h v hne g).map (Int.castRingHom K)).mulVec z =
      ((translation (PhysicalJet.profile h v hne) 1).map (Int.castRingHom K)).mulVec
        (copyMax (bands h v) hne g
          (((translation (PhysicalJet.profile h v hne) (-1)).map
            (Int.castRingHom K)).mulVec z)) := by
  simp only [retraction, Matrix.map_mul, ← Matrix.mulVec_mulVec,
    copyMatrix_map_mulVec]

theorem retraction_idempotent :
    retraction h v hne g * retraction h v hne g = retraction h v hne g := by
  let T := translation (PhysicalJet.profile h v hne) 1
  let R := translation (PhysicalJet.profile h v hne) (-1)
  let C := copyMatrix (bands h v) hne g
  have hRT : R * T = 1 := PhysicalJet.physical_inverse h v hne
  change (T*C*R)*(T*C*R) = T*C*R
  calc
    _ = T*(C*(R*T)*C)*R := by simp only [Matrix.mul_assoc]
    _ = T*C*R := by rw [hRT, Matrix.mul_one, copyMatrix_idempotent]

/-- Every original retained star, at every depth profile, is fixed. -/
theorem retraction_columns (D : Fin (r+1) → ℕ) :
    retraction h v hne g *
      (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D) =
        translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D := by
  let T := translation (PhysicalJet.profile h v hne) 1
  let R := translation (PhysicalJet.profile h v hne) (-1)
  let C := copyMatrix (bands h v) hne g
  have hRT : R * T = 1 := PhysicalJet.physical_inverse h v hne
  change (T*C*R)*(T*columns (bands h v) D) = T*columns (bands h v) D
  calc
    _ = T*C*(R*T)*columns (bands h v) D := by simp only [Matrix.mul_assoc]
    _ = T*columns (bands h v) D := by
      rw [hRT, Matrix.mul_one, Matrix.mul_assoc, copyMatrix_columns]

/-- Contragredient retraction preserves the entire retained pairing,
not just its determinant or one selected coordinate. -/
theorem dual_retained_pairing {K : Type*}
    (D : Fin (r+1) → ℕ) (Y : Matrix (Address (bands h v)) K ℤ) :
    ((retraction h v hne g).transpose * Y).transpose *
      (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D) =
    Y.transpose *
      (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    retraction_columns]

/-- Retract the already constructed integral dual, keeping its exact
identity table and all original retained directions. Its previous norm
price is not replaced by a new small-norm assumption. -/
theorem exists_retracted_integral_dual (D : Fin (r+1) → ℕ)
    (hD : ∀ i, 0 < D i) (hc : Pairwise (fun i j => (D i).Coprime (D j))) :
    ∃ Y : Matrix (Fin r) (Address (bands h v)) ℤ,
      Y * (translation (PhysicalJet.profile h v hne) 1 * columns (bands h v) D) = 1 ∧
        Y * retraction h v hne g = Y := by
  obtain ⟨Y, hY⟩ := PhysicalJet.physical_lift_left_inverse h v hne D hD hc
  refine ⟨Y * retraction h v hne g, ?_, ?_⟩
  · rw [Matrix.mul_assoc, retraction_columns, hY]
  · rw [Matrix.mul_assoc, retraction_idempotent]

theorem retraction_layer (a : Fin (r+1) → ℤ) :
    (retraction h v hne g).mulVec
      ((translation (PhysicalJet.profile h v hne) 1).mulVec
        (fun b : Address (bands h v) => a b.1)) =
      (translation (PhysicalJet.profile h v hne) 1).mulVec
        (fun b : Address (bands h v) => a b.1) := by
  rw [retraction_mulVec, Matrix.mulVec_mulVec, PhysicalJet.physical_inverse,
    Matrix.one_mulVec, copyMax_layer]

/-- The image is precisely the pre-existing common layer range. -/
theorem retraction_range (z : Address (bands h v) → ℤ) :
    (∃ y, (retraction h v hne g).mulVec y = z) ↔
      ∃ a : Fin (r+1) → ℤ,
        (translation (PhysicalJet.profile h v hne) 1).mulVec
          (fun b : Address (bands h v) => a b.1) = z := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun i => ((translation (PhysicalJet.profile h v hne) (-1)).mulVec y)
      (maxAddress (bands h v) hne g i), ?_⟩
    rw [retraction_mulVec]
    rfl
  · rintro ⟨a, rfl⟩
    exact ⟨_, retraction_layer h v hne g a⟩

theorem retraction_cleared
    (hg : ∀ a b : Address (bands h v),
      PhysicalJet.profile h v hne a ≤ PhysicalJet.profile h v hne b →
        g a.1 a.2.val ≤ g b.1 b.2.val)
    (N : ℤ) (z : Address (bands h v) → ℤ)
    (hz : DegreeCleared (bands h v) g N z) :
    DegreeCleared (bands h v) g N ((retraction h v hne g).mulVec z) := by
  rw [retraction_mulVec]
  exact translation_cleared (PhysicalJet.profile h v hne) _ hg N 1 _
    (copyMax_cleared (bands h v) hne g N _
      (translation_cleared (PhysicalJet.profile h v hne) _ hg N (-1) z hz))

/-- A cleared vector in the original common range is already an output.
No additional index is charged to the weighted physical lattice. -/
theorem retraction_cleared_range
    (hg : ∀ a b : Address (bands h v),
      PhysicalJet.profile h v hne a ≤ PhysicalJet.profile h v hne b →
        g a.1 a.2.val ≤ g b.1 b.2.val)
    (N : ℤ) (z : Address (bands h v) → ℤ) :
    (∃ y, DegreeCleared (bands h v) g N y ∧
      (retraction h v hne g).mulVec y = z) ↔
    DegreeCleared (bands h v) g N z ∧
      ∃ a : Fin (r+1) → ℤ,
        (translation (PhysicalJet.profile h v hne) 1).mulVec
          (fun b : Address (bands h v) => a b.1) = z := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨retraction_cleared h v hne g hg N y hy,
      (retraction_range h v hne g _).1 ⟨y, rfl⟩⟩
  · rintro ⟨hz, a, rfl⟩
    exact ⟨_, hz, retraction_layer h v hne g a⟩

/-- The full real norm price is polynomial in the original endpoint. -/
theorem retraction_energy (z : Address (bands h v) → ℝ) :
    (∑ a, (((retraction h v hne g).map (Int.castRingHom ℝ)).mulVec z a)^2) ≤
      (⌊h 0⌋₊ : ℝ)^9 * ∑ a, (z a)^2 := by
  let U : ℝ := ⌊h 0⌋₊
  let R := (translation (PhysicalJet.profile h v hne) (-1)).map (Int.castRingHom ℝ)
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hc : (Fintype.card (Address (bands h v)) : ℝ) ≤ U := by
    have hnat : Fintype.card (Address (bands h v)) ≤ ⌊h 0⌋₊ := by
      calc
        _ ≤ Fintype.card (PhysicalJet.Prefix ⌊h 0⌋₊) :=
          Fintype.card_le_of_embedding (PhysicalJet.physicalEmbedding h v hne)
        _ = _ := by simp [Nat.card_Ioc]
    dsimp [U]
    exact_mod_cast hnat
  have hcopy : (∑ a, (copyMax (bands h v) hne g (R.mulVec z) a)^2) ≤
      U * ∑ a, (R.mulVec z a)^2 :=
    (copyMax_energy (bands h v) hne g (R.mulVec z)).trans
      (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun a _ => sq_nonneg _))
  have hforward := (PhysicalJet.physical_energy h v hne
    (copyMax (bands h v) hne g (R.mulVec z))).1
  have hinverse := (PhysicalJet.physical_energy h v hne z).2
  rw [retraction_map_mulVec]
  calc
    _ ≤ U^4 * ∑ a, (copyMax (bands h v) hne g (R.mulVec z) a)^2 := hforward
    _ ≤ U^4 * (U * ∑ a, (R.mulVec z a)^2) :=
      mul_le_mul_of_nonneg_left hcopy (pow_nonneg hU _)
    _ ≤ U^4 * (U * (U^4 * ∑ a, (z a)^2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinverse hU) (pow_nonneg hU _)
    _ = _ := by dsimp [U]; ring

end Physical

/-- The existing paired Fourier pole degree on genuine integer addresses. -/
def pairedSlotDegree {r : ℕ} (p q : ℕ) (_i : Fin (r+1)) (k : ℕ) : ℕ :=
  (2 * k.factorization p * q + k.factorization p) - q

/-- For the actual paired degree the monotonicity premise is proved from
the original factorization profile, rather than assumed. -/
theorem paired_retraction_cleared {r : ℕ} (h : Fin (r+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty)
    (p : primeAxes (Finset.Ioc 0 ⌊h 0⌋₊)) (q : ℕ) (N : ℤ)
    (z : Address (bands h v) → ℤ)
    (hz : DegreeCleared (bands h v) (pairedSlotDegree p.val q) N z) :
    DegreeCleared (bands h v) (pairedSlotDegree p.val q) N
      ((retraction h v hne (pairedSlotDegree p.val q)).mulVec z) := by
  apply retraction_cleared h v hne _ ?_ N z hz
  intro a b hab
  have hp := hab p
  have hread (a : Address (bands h v)) :
      PhysicalJet.profile h v hne a p = a.2.val.factorization p.val := by
    change (PhysicalJet.physicalEmbedding h v hne a).val.factorization p.val = _
    rw [PhysicalJet.physicalEmbedding_val]
  rw [hread a, hread b] at hp
  exact Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hp)) hp) q

end RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalIntegralRetraction

#print axioms RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalIntegralRetraction.retraction_cleared_range
#print axioms RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalIntegralRetraction.dual_retained_pairing
#print axioms RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalIntegralRetraction.retraction_energy
#print axioms RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalIntegralRetraction.paired_retraction_cleared
