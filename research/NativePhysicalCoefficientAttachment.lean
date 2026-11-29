import «research.NativePhysicalJetTransport»
import «research.NativeWheelFitProjector»

/-!
# The nominal coefficient kernel on the original physical addresses

Hosted verification is recorded in the companion coefficient-attachment
note.

Each existing address carries the same measured nominal monomial. The
address is an external direct-sum index, not a new polynomial variable:
the prescribed multiindex, physical population and retained columns are
unchanged. The paired coefficient is exactly `WheelFit.tested`.

The common nominal factor cancels in equal-rank determinant ratios. Its
individual norm and finite-place prices are not replaced by an assigned
height. These constructions do not identify this direct sum with the
geometric theta kernel or establish the remaining signed height estimate.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open RHLean.Geometry.NativeTheta.Fock
open RHLean.Geometry.NativePrimeExponentJet

namespace RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalCoefficient

open RankOne WheelFit

/-- The actual nominal measured test, at every original external address.
No extra variable is inserted into the prescribed multiindex. -/
def onRows {S I : Type*} (α : S →₀ ℕ) (s : ℝ) (z : ℂ) (u : I → ℝ) :
    I → MvPolynomial S ℂ :=
  fun i => measuredTest α s (z * (u i : ℂ))

/-- Physical real amplitudes factor out of the existing paired test. -/
theorem tested_mul_real {S : Type*} (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (z z' : ℂ) (a b : ℝ) :
    tested α r h (z * (a : ℂ)) (z' * (b : ℂ)) =
      tested α r h z z' * ((a * b : ℝ) : ℂ) := by
  unfold tested
  rw [projected_test_pair, projected_test_pair]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- The coefficient pairing is taken on the same external addresses. -/
def rowPair {S I : Type*} [Fintype I] (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (z z' : ℂ) (u v : I → ℝ) : ℂ :=
  ∑ i, (h : ℂ) * fockInner (onRows α (Real.sqrt (r : ℝ)) z u i)
    (derivativeProjection α (onRows α (Real.sqrt (r : ℝ)) z' v i))

/-- The full direct-sum pairing uses the literal native arithmetic
coefficient, including both readings, the scale and the class multiplier. -/
theorem rowPair_eq {S I : Type*} [Fintype I] (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (z z' : ℂ) (u v : I → ℝ) :
    rowPair α r h z z' u v =
      tested α r h z z' * ∑ i, ((u i * v i : ℝ) : ℂ) := by
  change (∑ i, tested α r h (z * (u i : ℂ)) (z' * (v i : ℂ))) = _
  simp_rw [tested_mul_real]
  rw [Finset.mul_sum]

/-- In particular the coefficient can be the actual wheel character
reading, with the original inertia group and nominal source weights. -/
theorem readAt_pair {S I : Type*} [Fintype I] (e q d N p : ℕ)
    [Fact q.Prime] [Fact d.Prime] (P : Finset ℕ)
    (w : AlpogeNativeE0 × AlpogeNativeDyadicH e → ℝ)
    (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (χ ψ : AddChar ((alpogeNativeHostData e q d).inertia p) ℂ) (u v : I → ℝ) :
    rowPair α r h (readAt e q d N P w p χ) (readAt e q d N P w p ψ) u v =
      tested α r h (readAt e q d N P w p χ) (readAt e q d N P w p ψ) *
        ∑ i, ((u i * v i : ℝ) : ℂ) :=
  rowPair_eq α r h _ _ u v

/-- Integral physical amplitudes add no finite-place cost to the actual
paired coefficient: their remaining counting pairing is an integer. -/
theorem integer_rowPair_place {S I : Type*} [Fintype I] (p : ℕ) [Fact p.Prime]
    (ι : ℂ →+* PadicAlgCl p) (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (z z' : ℂ) (u v : I → ℤ) :
    ‖ι (rowPair α r h z z' (fun i => (u i : ℝ)) (fun i => (v i : ℝ)))‖ ≤
      ‖ι (tested α r h z z')‖ := by
  have hi : (∑ i, (((u i : ℝ) * (v i : ℝ) : ℝ) : ℂ)) =
      ((∑ i, u i * v i : ℤ) : ℂ) := by
    push_cast <;> rfl
  rw [rowPair_eq, hi, map_mul, map_intCast, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one (PadicAlgCl p) _)

/-- The existing native coefficient allowance therefore controls every
integer physical pairing, with both actual character readings retained. -/
theorem readAt_integer_pair_place {S I : Type*} [Fintype I] (e q d N p : ℕ)
    [Fact q.Prime] [Fact d.Prime] [Fact p.Prime]
    (hH : Formalism.FrobeniusOrbits.HostHyp q d) (ι : ℂ →+* PadicAlgCl p)
    (P : Finset ℕ) (w : AlpogeNativeE0 × AlpogeNativeDyadicH e → ℝ)
    (α : S →₀ ℕ) (r : ℚ) (hr : 0 < r) (h : ℕ)
    (χ ψ : AddChar ((alpogeNativeHostData e q d).inertia p) ℂ) (u v : I → ℤ) :
    ‖ι (rowPair α r h (readAt e q d N P w p χ) (readAt e q d N P w p ψ)
      (fun i => (u i : ℝ)) (fun i => (v i : ℝ)))‖ ≤
        (padicNorm p (payment α r h (wheel e q d N P w)) : ℝ) :=
  (integer_rowPair_place p ι α r h _ _ u v).trans
    ((exact_projector_price e q d N p hH ι P w α r hr h).1 χ ψ)

/-- The original derivative test recovers the common coefficient times
the physical amplitude; no division by the character reading occurs. -/
theorem derivative_read {S I : Type*} (α : S →₀ ℕ) (s : ℝ) (hs : 0 < s)
    (z : ℂ) (u : I → ℝ) (i : I) :
    fockInner (onRows α s z u i) (derivativeVector α s) = z * (u i : ℂ) :=
  (derivative_pair α s (z * (u i : ℂ)) hs).1

/-- An existing integral recovery matrix acts on those very derivative
readings. It changes neither the common scalar nor the physical frame. -/
theorem integer_recovery {S I J K : Type*} [Fintype I]
    (α : S →₀ ℕ) (s : ℝ) (hs : 0 < s) (z : ℂ)
    (B : Matrix J I ℤ) (A : Matrix I K ℤ) (j : K) :
    (B.map (Int.castRingHom ℂ)).mulVec
      (fun i => fockInner (onRows α s z (fun a => (A a j : ℝ)) i)
        (derivativeVector α s)) =
      fun a => z * ((B * A) a j : ℂ) := by
  funext a
  change (∑ i, (B a i : ℂ) *
      fockInner (onRows α s z (fun b => (A b j : ℝ)) i)
        (derivativeVector α s)) = z * ((∑ i, B a i * A i j : ℤ) : ℂ)
  simp_rw [derivative_read α s hs]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual Hasse inverse recovers every original profile on the
original address population, with the same nominal coefficient. -/
theorem physical_recovery {S : Type*} {d : ℕ} (h : Fin (d+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (D : Fin (d+1) → ℕ)
    (α : S →₀ ℕ) (s : ℝ) (hs : 0 < s) (z : ℂ) (j : Fin d) :
    ((translation (PhysicalJet.profile h v hne) (-1)).map (Int.castRingHom ℂ)).mulVec
      (fun i => fockInner
        (onRows α s z
          (fun a => ((translation (PhysicalJet.profile h v hne) 1 *
            columns (bands h v) D) a j : ℝ)) i)
        (derivativeVector α s)) =
      fun a => z * (columns (bands h v) D a j : ℂ) := by
  rw [integer_recovery α s hs, PhysicalJet.physical_decode]

/-- The coefficient's exact measured norm, with the complete nominal
factorial. The factor is shared, not bounded by a target-dependent value. -/
theorem measuredTest_norm {S : Type*} (α : S →₀ ℕ) (s : ℝ) (z : ℂ) :
    fockNormSq (measuredTest α s z) = s^2 * ‖z‖^2 / (multiFactorial α : ℝ) := by
  unfold measuredTest
  rw [fockNormSq_monomial, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, div_pow, mul_pow, sq_abs]
  have hf : (multiFactorial α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_pos α).ne'
  field_simp [hf] <;> ring

theorem onRows_norm {S I : Type*} (α : S →₀ ℕ) (s : ℝ) (z : ℂ)
    (u : I → ℝ) (i : I) :
    fockNormSq (onRows α s z u i) = fockNormSq (measuredTest α s z) * (u i)^2 := by
  rw [onRows, measuredTest_norm, measuredTest_norm, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- The original counting energy times one actual common Fock factor. -/
theorem onRows_energy {S I : Type*} [Fintype I] (α : S →₀ ℕ) (s : ℝ) (z : ℂ)
    (u : I → ℝ) :
    (∑ i, fockNormSq (onRows α s z u i)) =
      fockNormSq (measuredTest α s z) * ∑ i, (u i)^2 := by
  simp_rw [onRows_norm]
  rw [Finset.mul_sum]

/-- The existing paid physical norm bound holds for the attached nominal
tests without a new factorial or physical-degree loss. -/
theorem physical_energy {S : Type*} {d : ℕ} (h : Fin (d+1) → ℝ) (v : ℝ)
    (hne : ∀ i, (bands h v i).Nonempty) (α : S →₀ ℕ) (s : ℝ) (z : ℂ)
    (u : Address (bands h v) → ℝ) :
    let T := (translation (PhysicalJet.profile h v hne) 1).map (Int.castRingHom ℝ)
    let R := (translation (PhysicalJet.profile h v hne) (-1)).map (Int.castRingHom ℝ)
    (∑ i, fockNormSq (onRows α s z (T.mulVec u) i)) ≤
        (⌊h 0⌋₊ : ℝ)^4 * ∑ i, fockNormSq (onRows α s z u i) ∧
      (∑ i, fockNormSq (onRows α s z (R.mulVec u) i)) ≤
        (⌊h 0⌋₊ : ℝ)^4 * ∑ i, fockNormSq (onRows α s z u i) := by
  dsimp only
  constructor
  · rw [onRows_energy, onRows_energy]
    have H := mul_le_mul_of_nonneg_left (PhysicalJet.physical_energy h v hne u).1
      (fockNormSq_nonneg (measuredTest α s z))
    simpa only [mul_left_comm] using H
  · rw [onRows_energy, onRows_energy]
    have H := mul_le_mul_of_nonneg_left (PhysicalJet.physical_energy h v hne u).2
      (fockNormSq_nonneg (measuredTest α s z))
    simpa only [mul_left_comm] using H

/-- The retained coefficient matrix, evaluated on the same physical rows. -/
def pairMatrix {S I J K : Type*} [Fintype I] (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (z z' : ℂ) (X : Matrix I J ℝ) (Y : Matrix I K ℝ) : Matrix J K ℂ :=
  fun a b => rowPair α r h z z' (fun i => X i a) (fun i => Y i b)

theorem pairMatrix_eq {S I J K : Type*} [Fintype I] (α : S →₀ ℕ) (r : ℚ) (h : ℕ)
    (z z' : ℂ) (X : Matrix I J ℝ) (Y : Matrix I K ℝ) :
    pairMatrix α r h z z' X Y =
      tested α r h z z' • ((X.transpose * Y).map Complex.ofRealHom) := by
  ext a b
  rw [pairMatrix, rowPair_eq]
  change tested α r h z z' * (∑ i, ((X i a * Y i b : ℝ) : ℂ)) =
    tested α r h z z' * ((∑ i, X i a * Y i b : ℝ) : ℂ)
  push_cast <;> rfl

/-- Every original retained direction receives the same nominal scalar,
once per determinant dimension. -/
theorem pairMatrix_det {S I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (α : S →₀ ℕ) (r : ℚ) (h : ℕ) (z z' : ℂ) (X Y : Matrix I J ℝ) :
    (pairMatrix α r h z z' X Y).det =
      (tested α r h z z')^(Fintype.card J) * ((X.transpose * Y).det : ℂ) := by
  have hd : ((X.transpose * Y).map Complex.ofRealHom).det =
      ((X.transpose * Y).det : ℂ) := (Complex.ofRealHom.map_det _).symm
  rw [pairMatrix_eq, Matrix.det_smul, hd]

/-- The common nominal factorial, scale and character coefficient cancel
exactly for two frames of the original equal rank. -/
theorem pairMatrix_relative {S I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (α : S →₀ ℕ) (r : ℚ) (h : ℕ) (z z' : ℂ)
    (hz : tested α r h z z' ≠ 0) (X Y : Matrix I J ℝ) :
    (pairMatrix α r h z z' X X).det / (pairMatrix α r h z z' Y Y).det =
      ((X.transpose * X).det : ℂ) / ((Y.transpose * Y).det : ℂ) := by
  rw [pairMatrix_det, pairMatrix_det]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hz)

end RHLean.Analysis.AlpogeThin.SlotProjector.PhysicalCoefficient
