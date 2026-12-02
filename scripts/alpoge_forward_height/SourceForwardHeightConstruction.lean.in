import ForwardHeightSpine

/-!
Auxiliary source-derived construction of the exact forward-height cut.

Source: Alpöge with Claude, Sernau compact edition, Apache-2.0, pinned at
72fead102f663d5c7a407964a13dc0cf9d977207. See the pinned upstream LICENSE,
NOTICE and ATTRIBUTION.md. This file separates the finite completion and its
budget, then applies the nonterminal determinant theorem to the actual source
rows, twists, integral forms and class pairing.

The arithmetic producer is `Data.crude_rows`, including its common nonzero
scalar and its `CostsSquares` bound. Thus this is an auxiliary reconstruction
from the source arithmetic development, not an independent primitive proof on
RH_Lean's physical Hasse rows. No identification of those physical rows with
these arithmetic rows is asserted here. The original forward theorem and the
source terminal RH/GRH theorems are not imported or used.
-/

open Finset LinearMap Real Submodule LevelPlaces.LevelForm

namespace SourceForwardHeightConstruction

/-- Complete the retained family inside the original row space. Every added
row has the same twist-clearing scalar, is integral at every eligible finite
place after that scalar is applied, and has the stated all-conjugate norm
bound. The original retained rows are unchanged and `rowDim = n + k` records
the entire completed determinant population. -/
lemma exists_integral_completion {P : Parameters} (D : Data P)
    {n : ℕ} {y : Fin n → D.rows} (hy : LinearIndependent ℂ y) :
    ∃ c : D.MFoldTwist → ℂˣ,
      D.CostsSquares (2 * D.m * D.m) (c ·) ∧
      ∃ (k : ℕ) (z : Fin k → D.rows),
        LinearIndependent ℂ (Sum.elim y z) ∧ D.rowDim = n + k ∧
        (∀ a ϑ l [Fact l.Prime] (j : PadicPlace l), l.Coprime ϑ.levelNorm →
          (c ϑ / c 1 : ℂ) • D.Θ ϑ (z a) ∈ integralForms j) ∧
        ∀ a σ, (D.Θ 1 (z a)).normSqAt σ ≤
          exp (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2) := by
  obtain ⟨c, hc, hs⟩ := D.crude_rows
  choose k z hz hj hd using exists_extend_basis_of_span_eq_top hy
    ((hs ▸ span_image (D.goodProjTranslate 1)).trans
      (by simp [range_smul, NeZero.ne, Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using hz
  refine ⟨c, hc, k, z, hj, hd, ?_, ?_⟩
  · intro a ϑ l _ j hcoprime
    exact ez a ▸ Data.goodProjTranslate_mem_integralForms j
      ((hψ a).1 ϑ l j hcoprime) 1
  · intro a σ
    exact ez a ▸ Data.normSqAt_goodProjTranslate_le ((hψ a).2 σ)

/-- The full cost of the added rows: their Archimedean Gram contribution plus
their common scalar's height, with one copy per added direction. The retained
index is charged twice. The quota and the actual admissible-data magnitudes
pay this full complement without changing the retained rank. -/
lemma completion_budget {P : Parameters} {D : Data P} {n k : ℕ} {V δ : ℝ}
    (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (hd : D.rowDim = n + k) :
    V + k * (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2) + 2 * δ +
        k * ((2 * D.m * D.m : ℕ) * (2 * D.t * D.x ^ 999)) ≤
      V + 2 * δ + D.rowDim * D.b := by
  rw [add_right_comm V, add_assoc]
  simp [hd, field] at *
  grw [(D.le_of_hasLogBound : _ + _ ≤ 4⁻¹ * D.b ^ 3)]
  nlinarith [D.logB.exp_pos]

/-- Closed producer of the exact quantified cut. The proof uses one completed
Gram determinant, the original `IndexLe` matrices as its retained block, and
the scalar from `crude_rows` as its complementary block. Integrality is for
the actual conjugate pair of arithmetic lattices; the trivial stabilizers
justify the class-pairing bound. -/
theorem forwardHeightComparison : ForwardHeightComparison := by
  intro P D n y δ V hy hn hI hV θ hθ
  obtain ⟨e, he, hI⟩ := hI
  obtain ⟨c, hc, k, z, hj, hd, hzint, hznorm⟩ :=
    exists_integral_completion D hy
  refine (one_determinant D.Θ (by simp) hj (by simpa using hd)
    (fun _ ↦ norm_map_det_gram_le fun σ ↦ Sum.comp_elim .. ▸
      covolumeSq_elim_le (hznorm · σ) (hV σ))
    (by simp) (hc θ hθ) he (fun _ j ↦ (integralForms ⟨j⟩).carrier) k
    (fun ι j _ a _ b ↦ ?_)
    (fun ι j ↦ (hI _ ⟨j⟩ _ (hθ.1 ι)).imp'
      ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0 ((c (θ ι) / c 1 : ℂ) • 1))
      fun _ ↦ .imp
        (by grw [·]; simp [← RingHom.map_det, -RingHom.mapMatrix_apply])
        (by simpa [Matrix.one_apply] using!
          And.intro · fun a ↦ hzint a _ _ ⟨j⟩ (hθ.1 ι)))).mono
    (completion_budget hn hd) (fun _ ↦ le_rfl)
  simpa using (norm_inner_le_one _ _ ⟨j⟩
    (fun g ↦ by
      erw [D.classAut_eq_bot_of_le_chosenLevel
        (Subgroup.map_mono fun _ h ↦ funext fun _ ↦ (h (.inl _) ⟨⟩).2)
        (by bound [D.card_Y_le .refl])]) a b :)

end SourceForwardHeightConstruction
