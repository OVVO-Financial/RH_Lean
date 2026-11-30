import «research.NativePairedDeterminantChoice»
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Paired Auerbach recovery for the complete finite coefficient table

An actual nonzero full-size minor supplies a common selected matrix at
two nonarchimedean places. The verified paired determinant selection
makes its determinant maximal at both places. Cramer's rule then bounds
every original table coordinate after right multiplication by the same
nonsingular inverse.

The selected rows remain original rows or sums of two original rows.
The row index type and the complete table are unchanged. The result
constructs a common normalized basis; it asserts no bound on the index
of a prescribed original integral lattice under that basis change.
-/

set_option autoImplicit false
noncomputable section

namespace RHLean.Analysis.NativePairedAuerbach

open RHLean.Analysis.NativePairedDeterminantChoice

variable {I R K₁ K₂ : Type*} [Fintype I] [DecidableEq I] [Field R]
    [NormedField K₁] [IsUltrametricDist K₁]
    [NormedField K₂] [IsUltrametricDist K₂]

/-- The coordinate of an original row in the normalized basis is the
literal replacement-row determinant divided by the selected determinant. -/
theorem row_inverse_entry_eq_det_ratio
    (C : Matrix I I R) (hC : C.det ≠ 0) (v : I → R) (i : I) :
    Matrix.vecMul v C⁻¹ i = (C.updateRow i v).det / C.det := by
  have h := congrFun (Matrix.det_smul_inv_vecMul_eq_cramer_transpose C v
    (isUnit_iff_ne_zero.mpr hC)) i
  have hmul : C.det * Matrix.vecMul v C⁻¹ i = (C.updateRow i v).det := by
    simpa only [Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_transpose_apply] using h
  apply (eq_div_iff hC).mpr
  exact (mul_comm _ _).trans hmul

/-- All original table coordinates obey the same unit bound whenever the
selected determinant attains the original table's minor bound. The
replacement row is kept in the same original table. -/
theorem original_row_coordinate_le_one {T : Type*}
    (j : R →+* K₁) (table : T → I → R) (C : Matrix I I R)
    (hC : C.det ≠ 0)
    (hrows : ∀ i, ∃ a b,
      C i = table a ∨ C i = table b ∨ C i = table a + table b)
    (hmax : ∀ d : I → T, ‖j (tableRows table d).det‖ ≤ ‖j C.det‖)
    (a : T) (i : I) :
    ‖j (Matrix.vecMul (table a) C⁻¹ i)‖ ≤ 1 := by
  have hreplaced : ∀ k, ∃ b c,
      (C.updateRow i (table a)) k = table b ∨
      (C.updateRow i (table a)) k = table c ∨
      (C.updateRow i (table a)) k = table b + table c := by
    intro k
    by_cases hki : k = i
    · subst k
      exact ⟨a, a, Or.inl (by simp)⟩
    · simpa only [Matrix.updateRow_ne hki] using hrows k
  have hnum : ‖j (C.updateRow i (table a)).det‖ ≤ ‖j C.det‖ :=
    norm_det_le_table j table _ hmax (C.updateRow i (table a)) hreplaced
  rw [row_inverse_entry_eq_det_ratio C hC, map_div₀, norm_div]
  exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero j).mpr hC))).mpr hnum

/-- Construct one normalized basis for both places from a nonzero minor
of the actual complete table. The chosen original row families, selected
matrix, nonsingularity and every coordinate bound are all supplied here.

The nonzero-minor witness also supplies the necessary nonempty family of
row choices. No separate nonemptiness, height or index premise is used. -/
theorem finite_table_paired_auerbach {T : Type*} [Fintype T]
    (j₁ : R →+* K₁) (j₂ : R →+* K₂) (table : T → I → R)
    (hfull : ∃ d : I → T, (tableRows table d).det ≠ 0) :
    ∃ (a b : I → T) (C : Matrix I I R),
      (∀ i, C i = table (a i) ∨ C i = table (b i) ∨
        C i = table (a i) + table (b i)) ∧
      C.det ≠ 0 ∧ C * C⁻¹ = 1 ∧ C⁻¹ * C = 1 ∧
      (∀ t i, ‖j₁ (Matrix.vecMul (table t) C⁻¹ i)‖ ≤ 1 ∧
        ‖j₂ (Matrix.vecMul (table t) C⁻¹ i)‖ ≤ 1) := by
  obtain ⟨d, hd⟩ := hfull
  letI : Nonempty (I → T) := ⟨d⟩
  obtain ⟨a, b, C, hrows, _, _, hmax₁, hmax₂⟩ :=
    finite_table_paired_maxima j₁ j₂ table
  have hC : C.det ≠ 0 := by
    intro hzero
    have hbound := hmax₁ d
    rw [hzero, map_zero, norm_zero] at hbound
    exact (not_lt_of_ge hbound) (norm_pos_iff.mpr ((map_ne_zero j₁).mpr hd))
  have hrow : ∀ i, ∃ u v,
      C i = table u ∨ C i = table v ∨ C i = table u + table v :=
    fun i => ⟨a i, b i, hrows i⟩
  refine ⟨a, b, C, hrows, hC,
    Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC),
    Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC), ?_⟩
  intro t i
  exact ⟨original_row_coordinate_le_one j₁ table C hC hrow hmax₁ t i,
    original_row_coordinate_le_one j₂ table C hC hrow hmax₂ t i⟩

/-- The paired normalized basis retains every original row qualification
closed under addition. Both unit-coordinate bounds use this same basis. -/
theorem finite_table_paired_auerbach_qualified
    {T : Type*} [Fintype T]
    (j₁ : R →+* K₁) (j₂ : R →+* K₂) (table : T → I → R)
    (hfull : ∃ d : I → T, (tableRows table d).det ≠ 0)
    (P : (I → R) → Prop) (hadd : ∀ v w, P v → P w → P (v + w))
    (hP : ∀ a, P (table a)) :
    ∃ (a b : I → T) (C : Matrix I I R),
      (∀ i, P (C i)) ∧
      (∀ i, C i = table (a i) ∨ C i = table (b i) ∨
        C i = table (a i) + table (b i)) ∧
      C.det ≠ 0 ∧ C * C⁻¹ = 1 ∧ C⁻¹ * C = 1 ∧
      (∀ t i, ‖j₁ (Matrix.vecMul (table t) C⁻¹ i)‖ ≤ 1 ∧
        ‖j₂ (Matrix.vecMul (table t) C⁻¹ i)‖ ≤ 1) := by
  obtain ⟨a, b, C, hrows, hC, hright, hleft, hcoords⟩ :=
    finite_table_paired_auerbach j₁ j₂ table hfull
  refine ⟨a, b, C, ?_, hrows, hC, hright, hleft, hcoords⟩
  intro i
  rcases hrows i with h | h | h
  · rw [h]
    exact hP (a i)
  · rw [h]
    exact hP (b i)
  · rw [h]
    exact hadd _ _ (hP (a i)) (hP (b i))

end RHLean.Analysis.NativePairedAuerbach

#print axioms RHLean.Analysis.NativePairedAuerbach.finite_table_paired_auerbach
#print axioms RHLean.Analysis.NativePairedAuerbach.finite_table_paired_auerbach_qualified
