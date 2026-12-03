import «research.NativeSharedBoundaryQuotient»
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Paired comparison Grams retaining the actual source scalar

For a fixed ambient Hermitian matrix G and a rectangular complex frame B
with nonsingular measured Gram M = Bᴴ G B, the projected comparison frame
is B M⁻¹ Γ. Its measured Gram determinant paired with the measured Gram
determinant of B is exactly star(det Γ) * det Γ. In particular, an actual
factorization Γ = γ • C retains (star γ * γ)^d. The ambient metric is kept
explicit, so no coordinate isometry is needed to instantiate this algebra.

The weighted version permits arbitrary square amplitude matrices on the
two sectors. Neither positivity of G nor invertibility of Γ or the
amplitude matrices is assumed. These are algebraic identities; they do not
supply integralizers, an arithmetic allowance, or the final native signed
bound.

Hosted verification required; no local Lean execution.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

namespace RHLean.Analysis.AlpogeThin.SlotProjector.PairedComparisonGram

open StarQuotient (matrixProduct)

/-- The pinned nonsingular matrix inverse, with its instance explicit. -/
abbrev matrixInverse {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  @Inv.inv (Matrix (Fin d) (Fin d) ℂ) Matrix.inv M

/-- The complex Gram measured in the supplied fixed ambient metric. -/
def gram {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  matrixProduct (matrixProduct B.conjTranspose G) B

/-- The metric-dual frame before inserting the actual comparison matrix. -/
def dualFrame {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ) :
    Matrix I (Fin d) ℂ :=
  matrixProduct B (matrixInverse (gram G B))

/-- Projected comparison columns, retaining the full supplied matrix Γ. -/
def projectedFrame {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix I (Fin d) ℂ :=
  matrixProduct (dualFrame G B) Γ

/-- Counting measure is the identity-metric specialization. -/
theorem gram_one {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (B : Matrix I (Fin d) ℂ) :
    gram (1 : Matrix I I ℂ) B = matrixProduct B.conjTranspose B := by
  change ((B.conjTranspose * (1 : Matrix I I ℂ)) * B :
    Matrix (Fin d) (Fin d) ℂ) = B.conjTranspose * B
  rw [Matrix.mul_one]

theorem gram_conjTranspose {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ) (hG : G.conjTranspose = G) :
    (gram G B).conjTranspose = gram G B := by
  change ((B.conjTranspose * G) * B : Matrix (Fin d) (Fin d) ℂ).conjTranspose =
    (B.conjTranspose * G) * B
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hG, Matrix.mul_assoc]

/-- Right multiplication changes the actual Gram by congruence. -/
theorem gram_mul {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    gram G (matrixProduct B A) =
      matrixProduct (matrixProduct A.conjTranspose (gram G B)) A := by
  change (((B * A : Matrix I (Fin d) ℂ).conjTranspose * G) *
      (B * A : Matrix I (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
    (A.conjTranspose * ((B.conjTranspose * G) * B)) * A
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem gram_mul_det {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (gram G (matrixProduct B A)).det =
      (gram G B).det * (star A.det * A.det) := by
  rw [gram_mul G B A]
  change ((A.conjTranspose * gram G B) * A : Matrix (Fin d) (Fin d) ℂ).det =
    (gram G B).det * (star A.det * A.det)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

theorem gram_dualFrame {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (hG : G.conjTranspose = G) (hB : (gram G B).det ≠ 0) :
    gram G (dualFrame G B) = matrixInverse (gram G B) := by
  have hunit : IsUnit (gram G B).det := isUnit_iff_ne_zero.mpr hB
  rw [dualFrame, gram_mul]
  change ((((gram G B)⁻¹).conjTranspose * gram G B) * (gram G B)⁻¹ :
    Matrix (Fin d) (Fin d) ℂ) = (gram G B)⁻¹
  rw [Matrix.conjTranspose_nonsing_inv,
    gram_conjTranspose G B hG, Matrix.nonsing_inv_mul (gram G B) hunit, Matrix.one_mul]

/-- The projected frame preserves the actual cross-comparison matrix. -/
theorem projectedFrame_cross {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (Γ : Matrix (Fin d) (Fin d) ℂ) (hB : (gram G B).det ≠ 0) :
    matrixProduct (matrixProduct B.conjTranspose G) (projectedFrame G B Γ) = Γ := by
  have hunit : IsUnit (gram G B).det := isUnit_iff_ne_zero.mpr hB
  change ((B.conjTranspose * G) *
      ((B * (gram G B)⁻¹ : Matrix I (Fin d) ℂ) * Γ) :
    Matrix (Fin d) (Fin d) ℂ) = Γ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change ((gram G B * (gram G B)⁻¹) * Γ : Matrix (Fin d) (Fin d) ℂ) = Γ
  rw [Matrix.mul_nonsing_inv (gram G B) hunit, Matrix.one_mul]

theorem gram_projectedFrame {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (Γ : Matrix (Fin d) (Fin d) ℂ)
    (hG : G.conjTranspose = G) (hB : (gram G B).det ≠ 0) :
    gram G (projectedFrame G B Γ) =
      matrixProduct (matrixProduct Γ.conjTranspose (matrixInverse (gram G B))) Γ := by
  rw [projectedFrame, gram_mul, gram_dualFrame G B hG hB]

/-- Reciprocal Gram factors cancel, while the full comparison determinant
remains. This also covers dimension zero and singular Γ. -/
theorem paired_gram_det {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (Γ : Matrix (Fin d) (Fin d) ℂ)
    (hG : G.conjTranspose = G) (hB : (gram G B).det ≠ 0) :
    (gram G B).det * (gram G (projectedFrame G B Γ)).det = star Γ.det * Γ.det := by
  have hunit : IsUnit (gram G B).det := isUnit_iff_ne_zero.mpr hB
  have hcancel : (gram G B).det * ((gram G B)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv (gram G B) hunit, Matrix.det_one]
  rw [projectedFrame, gram_mul_det, gram_dualFrame G B hG hB]
  change (gram G B).det * (((gram G B)⁻¹).det * (star Γ.det * Γ.det)) =
    star Γ.det * Γ.det
  rw [← mul_assoc, hcancel, one_mul]

/-- An actual source scalar in Γ survives with its full dimension. -/
theorem paired_gram_det_smul {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (γ : ℂ) (C : Matrix (Fin d) (Fin d) ℂ)
    (hG : G.conjTranspose = G) (hB : (gram G B).det ≠ 0) :
    (gram G B).det * (gram G (projectedFrame G B (γ • C))).det =
      (star γ * γ)^d * (star C.det * C.det) := by
  rw [paired_gram_det G B (γ • C) hG hB]
  simp only [Matrix.det_smul, Fintype.card_fin, star_mul, star_pow, mul_pow]
  ring

/-- Arbitrary original amplitude factors contribute their exact squared
determinant. No arithmetic price or integrality is inferred from this identity. -/
theorem paired_gram_det_weighted {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (Γ A Z : Matrix (Fin d) (Fin d) ℂ)
    (hG : G.conjTranspose = G) (hB : (gram G B).det ≠ 0) :
    (gram G (matrixProduct B A)).det *
        (gram G (matrixProduct (projectedFrame G B Γ) Z)).det =
      (star (A.det * Z.det) * (A.det * Z.det)) * (star Γ.det * Γ.det) := by
  rw [gram_mul_det G B A, gram_mul_det G (projectedFrame G B Γ) Z]
  calc
    _ = ((gram G B).det * (gram G (projectedFrame G B Γ)).det) *
        (star (A.det * Z.det) * (A.det * Z.det)) := by
      rw [star_mul]
      ring
    _ = _ := by
      rw [paired_gram_det G B Γ hG hB]
      ring

/-- The weighted pair retains both the actual source factor and the
complete native amplitude determinant. -/
theorem paired_gram_det_weighted_smul {I : Type*} [Fintype I] {d : ℕ}
    (G : Matrix I I ℂ) (B : Matrix I (Fin d) ℂ)
    (γ : ℂ) (C A Z : Matrix (Fin d) (Fin d) ℂ)
    (hG : G.conjTranspose = G) (hB : (gram G B).det ≠ 0) :
    (gram G (matrixProduct B A)).det *
        (gram G (matrixProduct (projectedFrame G B (γ • C)) Z)).det =
      (star (A.det * Z.det) * (A.det * Z.det)) *
        (star γ * γ)^d * (star C.det * C.det) := by
  rw [paired_gram_det_weighted G B (γ • C) A Z hG hB]
  simp only [Matrix.det_smul, Fintype.card_fin, star_mul, star_pow, mul_pow]
  ring

end RHLean.Analysis.AlpogeThin.SlotProjector.PairedComparisonGram
