import «research.NativePairedCoefficientChoice»
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# One determinant-maximizing table choice at two places

The determinant below is the literal `Matrix.det`. Its additivity in one
row and the verified two-place three-choice lemma select one common row
family. A second row induction proves the upper bound by the original
finite table minors. Thus the same matrix attains both maxima, including
in residue characteristic two.

The row index type is unchanged. Selected rows are original table rows or
sums of two original table rows, so every qualification closed under
addition is preserved. The other rows of the complete table remain in
the maximization. No lattice equality, integral inverse, retained-rank
identification, or arithmetic determinant estimate is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace RHLean.Analysis.NativePairedDeterminantChoice

open RHLean.Analysis.NativePairedCoefficientChoice

variable {I R K₁ K₂ : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    [NormedField K₁] [IsUltrametricDist K₁]
    [NormedField K₂] [IsUltrametricDist K₂]

/-- The actual determinant, as an additive map in one specified row. -/
private def rowDet (A : Matrix I I R) (i : I) : (I → R) →+ R where
  toFun v := (A.updateRow i v).det
  map_zero' := Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp)
  map_add' v w := Matrix.det_updateRow_add A i v w

/-- Select the rows in `s`, keeping the common outside rows fixed. -/
private theorem paired_rows_on
    (j₁ : R →+* K₁) (j₂ : R →+* K₂) (s : Finset I)
    (A B : Matrix I I R) (hAB : ∀ i, i ∉ s → A i = B i) :
    ∃ C : Matrix I I R,
      (∀ i, C i = A i ∨ C i = B i ∨ C i = A i + B i) ∧
      (∀ i, i ∉ s → C i = A i) ∧
      ‖j₁ A.det‖ ≤ ‖j₁ C.det‖ ∧ ‖j₂ B.det‖ ≤ ‖j₂ C.det‖ := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
      have h : A = B := funext fun i => hAB i (by simp)
      subst B
      exact ⟨A, fun _ => Or.inl rfl, fun _ _ => rfl, le_rfl, le_rfl⟩
  | @insert i s hi ih =>
      obtain ⟨v, hv, hv₁, hv₂⟩ := two_place_norm_choice
        (j₁.toAddMonoidHom.comp (rowDet A i))
        (j₂.toAddMonoidHom.comp (rowDet B i)) (A i) (B i)
      change ‖j₁ (A.updateRow i v).det‖ =
        max ‖j₁ (A.updateRow i (A i)).det‖
          ‖j₁ (A.updateRow i (B i)).det‖ at hv₁
      change ‖j₂ (B.updateRow i v).det‖ =
        max ‖j₂ (B.updateRow i (A i)).det‖
          ‖j₂ (B.updateRow i (B i)).det‖ at hv₂
      rw [Matrix.updateRow_eq_self] at hv₁ hv₂
      have h₁ : ‖j₁ A.det‖ ≤ ‖j₁ (A.updateRow i v).det‖ :=
        (le_max_left _ _).trans_eq hv₁.symm
      have h₂ : ‖j₂ B.det‖ ≤ ‖j₂ (B.updateRow i v).det‖ :=
        (le_max_right _ _).trans_eq hv₂.symm
      have hagree : ∀ k, k ∉ s →
          (A.updateRow i v) k = (B.updateRow i v) k := by
        intro k hk
        by_cases hki : k = i
        · subst k
          simp
        · simpa only [Matrix.updateRow_ne hki] using
            hAB k (by simp [hki, hk])
      obtain ⟨C, hC, hfixed, hC₁, hC₂⟩ :=
        ih (A.updateRow i v) (B.updateRow i v) hagree
      refine ⟨C, ?_, ?_, h₁.trans hC₁, h₂.trans hC₂⟩
      · intro k
        by_cases hki : k = i
        · subst k
          have hCi : C i = v := by simpa using hfixed i hi
          rw [hCi]
          exact hv
        · simpa only [Matrix.updateRow_ne hki] using hC k
      · intro k hk
        have hki : k ≠ i := by
          intro h
          subst k
          exact hk (Finset.mem_insert_self i s)
        have hks : k ∉ s := fun h => hk (Finset.mem_insert_of_mem h)
        simpa only [Matrix.updateRow_ne hki] using hfixed k hks

/-- A single square matrix preserves the determinant bound of `A` at the
first place and of `B` at the second place. Every row is selected from the
two original rows or their sum, on exactly the original row index type. -/
theorem paired_rows
    (j₁ : R →+* K₁) (j₂ : R →+* K₂) (A B : Matrix I I R) :
    ∃ C : Matrix I I R,
      (∀ i, C i = A i ∨ C i = B i ∨ C i = A i + B i) ∧
      ‖j₁ A.det‖ ≤ ‖j₁ C.det‖ ∧ ‖j₂ B.det‖ ≤ ‖j₂ C.det‖ := by
  obtain ⟨C, hC, _, h₁, h₂⟩ := paired_rows_on j₁ j₂ Finset.univ A B
    (fun i hi => False.elim (hi (Finset.mem_univ i)))
  exact ⟨C, hC, h₁, h₂⟩

/-- The square coefficient matrix of a row family in the original table.
Repeated row indices are allowed; their determinants vanish as usual. -/
def tableRows {T : Type*} (table : T → I → R) (a : I → T) : Matrix I I R :=
  fun i => table (a i)

/-- The upper bound uses every original table minor. Addition in selected
rows cannot exceed that bound at a nonarchimedean place. -/
private theorem norm_det_le_table_on {T : Type*}
    (j : R →+* K₁) (table : T → I → R) (P : ℝ)
    (hP : ∀ a : I → T, ‖j (tableRows table a).det‖ ≤ P)
    (s : Finset I) (C : Matrix I I R)
    (hout : ∀ i, i ∉ s → ∃ a, C i = table a)
    (hin : ∀ i, i ∈ s → ∃ a b,
      C i = table a ∨ C i = table b ∨ C i = table a + table b) :
    ‖j C.det‖ ≤ P := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
      choose a ha using fun i => hout i (by simp)
      have hC : C = tableRows table a := funext ha
      rw [hC]
      exact hP a
  | @insert i s hi ih =>
      have hrec (a : T) : ‖j (C.updateRow i (table a)).det‖ ≤ P := by
        apply ih (C.updateRow i (table a))
        · intro k hk
          by_cases hki : k = i
          · subst k
            exact ⟨a, by simp⟩
          · obtain ⟨b, hb⟩ := hout k (by simp [hki, hk])
            exact ⟨b, by simpa only [Matrix.updateRow_ne hki] using hb⟩
        · intro k hk
          have hki : k ≠ i := by
            intro h
            subst k
            exact hi hk
          simpa only [Matrix.updateRow_ne hki] using
            hin k (Finset.mem_insert_of_mem hk)
      obtain ⟨a, b, hrow⟩ := hin i (Finset.mem_insert_self i s)
      rcases hrow with ha | hb | hab
      · have heq : C.updateRow i (table a) = C := by
          rw [← ha, Matrix.updateRow_eq_self]
        simpa only [heq] using hrec a
      · have heq : C.updateRow i (table b) = C := by
          rw [← hb, Matrix.updateRow_eq_self]
        simpa only [heq] using hrec b
      · have heq : C.updateRow i (table a + table b) = C := by
          rw [← hab, Matrix.updateRow_eq_self]
        calc
          ‖j C.det‖ = ‖j (C.updateRow i (table a + table b)).det‖ := by rw [heq]
          _ = ‖j (C.updateRow i (table a)).det +
              j (C.updateRow i (table b)).det‖ := by
            rw [Matrix.det_updateRow_add, map_add]
          _ ≤ max ‖j (C.updateRow i (table a)).det‖
              ‖j (C.updateRow i (table b)).det‖ :=
            IsUltrametricDist.norm_add_le_max _ _
          _ ≤ P := max_le (hrec a) (hrec b)

/-- Any rowwise selection from original table rows and sums of two such
rows obeys the original minor bound, with no multiplicity factor. -/
theorem norm_det_le_table {T : Type*}
    (j : R →+* K₁) (table : T → I → R) (P : ℝ)
    (hP : ∀ a : I → T, ‖j (tableRows table a).det‖ ≤ P)
    (C : Matrix I I R)
    (hC : ∀ i, ∃ a b,
      C i = table a ∨ C i = table b ∨ C i = table a + table b) :
    ‖j C.det‖ ≤ P :=
  norm_det_le_table_on j table P hP Finset.univ C
    (fun i hi => False.elim (hi (Finset.mem_univ i))) (fun i _ => hC i)

/-- A finite table has one row family attaining its maximum determinant
norm at both places. The two maximizing original families are constructed
inside the theorem. No separation or nonzero-minor premise is needed.

Nonemptiness is required only for the set of row families `I → T`; this
also includes the empty determinant when the row type `I` is empty. -/
theorem finite_table_paired_maxima {T : Type*} [Fintype T] [Nonempty (I → T)]
    (j₁ : R →+* K₁) (j₂ : R →+* K₂) (table : T → I → R) :
    ∃ (a b : I → T) (C : Matrix I I R),
      (∀ i, C i = table (a i) ∨ C i = table (b i) ∨
        C i = table (a i) + table (b i)) ∧
      ‖j₁ C.det‖ = ‖j₁ (tableRows table a).det‖ ∧
      ‖j₂ C.det‖ = ‖j₂ (tableRows table b).det‖ ∧
      (∀ d : I → T, ‖j₁ (tableRows table d).det‖ ≤ ‖j₁ C.det‖) ∧
      (∀ d : I → T, ‖j₂ (tableRows table d).det‖ ≤ ‖j₂ C.det‖) := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (I → T))
    (fun d => ‖j₁ (tableRows table d).det‖) Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset (I → T))
    (fun d => ‖j₂ (tableRows table d).det‖) Finset.univ_nonempty
  have hA : ∀ d : I → T, ‖j₁ (tableRows table d).det‖ ≤
      ‖j₁ (tableRows table a).det‖ := fun d => ha d (Finset.mem_univ d)
  have hB : ∀ d : I → T, ‖j₂ (tableRows table d).det‖ ≤
      ‖j₂ (tableRows table b).det‖ := fun d => hb d (Finset.mem_univ d)
  obtain ⟨C, hC, h₁, h₂⟩ := paired_rows j₁ j₂ (tableRows table a) (tableRows table b)
  have hrows : ∀ i, C i = table (a i) ∨ C i = table (b i) ∨
      C i = table (a i) + table (b i) := hC
  have hupper₁ : ‖j₁ C.det‖ ≤ ‖j₁ (tableRows table a).det‖ :=
    norm_det_le_table j₁ table _ hA C (fun i => ⟨a i, b i, hrows i⟩)
  have hupper₂ : ‖j₂ C.det‖ ≤ ‖j₂ (tableRows table b).det‖ :=
    norm_det_le_table j₂ table _ hB C (fun i => ⟨a i, b i, hrows i⟩)
  exact ⟨a, b, C, hrows, le_antisymm hupper₁ h₁, le_antisymm hupper₂ h₂,
    fun d => (hA d).trans h₁, fun d => (hB d).trans h₂⟩

/-- Every additive qualification on the original table survives the
same paired-maximizing choice, with no extra row or scalar multiplier. -/
theorem finite_table_paired_maxima_qualified
    {T : Type*} [Fintype T] [Nonempty (I → T)]
    (j₁ : R →+* K₁) (j₂ : R →+* K₂) (table : T → I → R)
    (P : (I → R) → Prop) (hadd : ∀ v w, P v → P w → P (v + w))
    (hP : ∀ a, P (table a)) :
    ∃ (a b : I → T) (C : Matrix I I R),
      (∀ i, P (C i)) ∧
      (∀ i, C i = table (a i) ∨ C i = table (b i) ∨
        C i = table (a i) + table (b i)) ∧
      ‖j₁ C.det‖ = ‖j₁ (tableRows table a).det‖ ∧
      ‖j₂ C.det‖ = ‖j₂ (tableRows table b).det‖ ∧
      (∀ d : I → T, ‖j₁ (tableRows table d).det‖ ≤ ‖j₁ C.det‖) ∧
      (∀ d : I → T, ‖j₂ (tableRows table d).det‖ ≤ ‖j₂ C.det‖) := by
  obtain ⟨a, b, C, hC, h₁, h₂, hmax₁, hmax₂⟩ :=
    finite_table_paired_maxima j₁ j₂ table
  refine ⟨a, b, C, ?_, hC, h₁, h₂, hmax₁, hmax₂⟩
  intro i
  rcases hC i with h | h | h
  · rw [h]
    exact hP (a i)
  · rw [h]
    exact hP (b i)
  · rw [h]
    exact hadd _ _ (hP (a i)) (hP (b i))

end RHLean.Analysis.NativePairedDeterminantChoice

#print axioms RHLean.Analysis.NativePairedDeterminantChoice.paired_rows
#print axioms RHLean.Analysis.NativePairedDeterminantChoice.finite_table_paired_maxima_qualified
