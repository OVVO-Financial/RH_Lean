import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Native primitive projective character lift

The affine wheel seats are extended by one projective seat. The finite
character matrix has exact real Gram q I; reduction in the degree-one
character coordinate is governed by two moments. The conjugate
integrality condition cannot be omitted from the eventual height bill.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Matrix Finset

namespace RHLean.Analysis.NativeProjectiveCharacter

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {R : Type*} [Zero R] [One R]

/-- The actual projective matrix of a finite-field multiplicative
character, in the two affine charts. None is the additional seat. -/
def conference (f : F → R) : Matrix (Option F) (Option F) R :=
  fun i j => match i,j with
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some s, some t => f (s+t)

omit [DecidableEq F] in
private theorem star_mul_self_char (χ : MulChar F ℂ) (a : F) :
    star (χ a)*χ a = (1 : MulChar F ℂ) a := by
  rw [MulChar.star_apply', ← MulChar.mul_apply, MulChar.inv_mul]

omit [DecidableEq F] in
private theorem char_shift (χ : MulChar F ℂ) (hχ : χ ≠ 1) (t : F) :
    (∑ s : F, χ (s+t)) = 0 := by
  calc
    _ = ∑ s : F, χ s := Equiv.sum_comp (Equiv.addRight t) χ
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

omit [DecidableEq F] in
private theorem star_char_shift (χ : MulChar F ℂ) (hχ : χ ≠ 1) (t : F) :
    (∑ s : F, star (χ (s+t))) = 0 := by
  have h := congrArg (starRingEnd ℂ) (char_shift χ hχ t)
  simpa only [map_sum, map_zero, starRingEnd_apply] using h

/-- The diagonal autocorrelation counts the actual nonzero seats. -/
theorem diagonal_correlation (χ : MulChar F ℂ) (t : F) :
    (∑ s : F, star (χ (s+t))*χ (s+t)) + 1 = (Fintype.card F:ℂ) := by
  simp_rw [star_mul_self_char]
  have h : (∑ s : F, (1 : MulChar F ℂ) (s+t)) = (Fintype.card Fˣ:ℂ) :=
    (Equiv.sum_comp (Equiv.addRight t) (1 : MulChar F ℂ)).trans MulChar.sum_one_eq_card_units
  rw [h]
  exact_mod_cast (Fintype.card_eq_card_units_add_one (α := F)).symm

omit [DecidableEq F] in
/-- Distinct affine columns have correlation -1; the single projective
seat supplies precisely the missing +1. -/
theorem off_diagonal_correlation (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (t u : F) (htu : t ≠ u) :
    (∑ s : F, star (χ (s+t))*χ (s+u)) = -1 := by
  let d := u-t
  have hd : d ≠ 0 := sub_ne_zero.mpr htu.symm
  let e : F ≃ F := (Equiv.mulLeft₀ d hd).trans (Equiv.subRight t)
  have unit_d : star (χ d)*χ d = 1 :=
    (star_mul_self_char χ d).trans (MulChar.one_apply hd.isUnit)
  have unit_neg : star (χ (-1:F))*χ (-1:F) = 1 :=
    (star_mul_self_char χ (-1)).trans (MulChar.one_apply (by simp))
  calc
    _ = ∑ z : F, star (χ (e z+t))*χ (e z+u) :=
      (e.sum_comp (fun s => star (χ (s+t))*χ (s+u))).symm
    _ = ∑ z : F, star (χ z)*χ (1+z) := by
      apply sum_congr rfl
      intro z _
      change star (χ (d*z-t+t))*χ (d*z-t+u) = _
      rw [sub_add_cancel, show d*z-t+u=d*(1+z) by dsimp [d]; ring,
        map_mul, map_mul, star_mul]
      calc
        _ = (star (χ d)*χ d)*(star (χ z)*χ (1+z)) := by ring
        _ = _ := by rw [unit_d, one_mul]
    _ = ∑ z : F, star (χ (-z))*χ (1-z) := by
      have neg_apply (z : F) : (Equiv.neg F) z = -z := rfl
      simpa only [neg_apply, sub_eq_add_neg] using
        (Equiv.sum_comp (Equiv.neg F) (fun z => star (χ z)*χ (1+z))).symm
    _ = star (χ (-1:F))*jacobiSum χ⁻¹ χ := by
      rw [jacobiSum, mul_sum]
      apply sum_congr rfl
      intro z _
      rw [show -z=(-1:F)*z by ring, map_mul, star_mul,
        MulChar.star_apply' χ z]
      ring
    _ = -1 := by
      rw [jacobiSum_comm, jacobiSum_nontrivial_inv hχ, mul_neg, unit_neg]

/-- Exact Gram of the genuine primitive projective character transform. -/
theorem conference_gram (χ : MulChar F ℂ) (hχ : χ ≠ 1) :
    (conference χ)ᴴ * conference χ =
      (Fintype.card F:ℂ) • (1 : Matrix (Option F) (Option F) ℂ) := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none => simp [conference]
    | some t => simp [conference, char_shift χ hχ t]
  | some t =>
    cases j with
    | none =>
      simpa [conference] using star_char_shift χ hχ t
    | some u =>
      by_cases h : t = u
      · subst u
        rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        change star (1 : ℂ) * 1 + (∑ s : F, star (χ (s+t)) * χ (s+t)) = _
        rw [star_one, one_mul, add_comm]
        exact diagonal_correlation χ t
      · have h' : (some t : Option F) ≠ some u := fun e => h (Option.some.inj e)
        rw [Matrix.smul_apply, Matrix.one_apply_ne h', smul_zero]
        change star (1 : ℂ) * 1 + (∑ s : F, star (χ (s+t)) * χ (s+u)) = 0
        rw [star_one, one_mul, off_diagonal_correlation χ hχ t u h, add_neg_cancel]

/-- Real squared volume contraction on the actual padded observations;
all nontrivial character twists have the same complex Gram. -/
def contract {J : Type*} (χ : MulChar F ℂ)
    (X : Matrix (Option F) J ℂ) : Matrix (Option F) J ℂ :=
  ((Fintype.card F:ℂ)⁻¹) • (conference χ * X)

theorem contract_gram {J : Type*} (χ : MulChar F ℂ) (hχ : χ ≠ 1)
    (X : Matrix (Option F) J ℂ) :
    (contract χ X)ᴴ * contract χ X =
      ((Fintype.card F:ℂ)⁻¹) • (Xᴴ * X) := by
  have hq : (Fintype.card F:ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card F ≠ 0)
  have hstar : star ((Fintype.card F:ℂ)⁻¹) = (Fintype.card F:ℂ)⁻¹ := by simp
  have hG : (conference χ * X)ᴴ * (conference χ * X) =
      (Fintype.card F:ℂ) • (Xᴴ * X) := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Xᴴ, conference_gram χ hχ, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  rw [contract, Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hG, smul_smul]
  congr 1
  field_simp [hq]

/-- Degree-one residue matrix. The whole reduction is determined by
two explicit source moments, not by one maximum degree per seat. -/
def moment0 (v : Option F → F) : F := ∑ t : F, v (some t)

def moment1 (v : Option F → F) : F :=
  v none + ∑ t : F, t * v (some t)

omit [DecidableEq F] in
theorem linear_reduction_none (v : Option F → F) :
    (conference (id : F → F) *ᵥ v) none = moment0 v := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, conference, moment0]

omit [DecidableEq F] in
theorem linear_reduction_some (v : Option F → F) (s : F) :
    (conference (id : F → F) *ᵥ v) (some s) =
      s * moment0 v + moment1 v := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, conference, id_eq, one_mul,
    moment0, moment1, add_mul, sum_add_distrib, mul_sum]
  ring

omit [DecidableEq F] in
theorem linear_kernel (v : Option F → F) :
    conference (id : F → F) *ᵥ v = 0 ↔ moment0 v = 0 ∧ moment1 v = 0 := by
  constructor
  · intro h
    have h0 := congrFun h none
    have h1 := congrFun h (some (0:F))
    rw [linear_reduction_none] at h0
    rw [linear_reduction_some, zero_mul, zero_add] at h1
    exact ⟨h0,h1⟩
  · rintro ⟨h0,h1⟩
    funext i
    cases i with
    | none => rw [linear_reduction_none,h0]; rfl
    | some s => rw [linear_reduction_some,h0,h1,mul_zero,add_zero]; rfl

theorem two_moments_surjective :
    Function.Surjective (fun v : Option F → F => (moment0 v,moment1 v)) := by
  intro b
  refine ⟨fun i => match i with | none => b.2 | some t => if t=0 then b.1 else 0,?_⟩
  ext <;> simp [moment0,moment1]

/-- A genuine all-place inexpensive contraction of a constant affine
block: the primitive character transform is exactly q times a single
coordinate, independent of the choice of nontrivial character. -/
theorem constant_affine (χ : MulChar F ℂ) (hχ : χ ≠ 1) (a : ℂ) :
    conference χ *ᵥ (fun i => match i with | none => 0 | some _ => a) =
      Pi.single none ((Fintype.card F:ℂ)*a) := by
  classical
  funext i
  cases i with
  | none => simp [Matrix.mulVec, dotProduct, Fintype.sum_option, conference, nsmul_eq_mul]
  | some s =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, conference, mul_zero,
      zero_add, ← sum_mul, Pi.single_eq_of_ne (Option.some_ne_none s)]
    rw [show (∑ t : F, χ (s+t))=0 by simpa only [add_comm] using char_shift χ hχ s,
      zero_mul]

end RHLean.Analysis.NativeProjectiveCharacter
