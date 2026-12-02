import Mathlib

/-!
# One additive coefficient choice at two nonarchimedean places

Among `a`, `b`, and `a + b`, one candidate attains the larger input
magnitude at both places. Applying this first to sections and then to
coefficient functionals gives one pair among at most nine pairs, with
only coefficients zero and one. No residue-characteristic restriction,
jet-surjectivity assumption, or new height is introduced.

The result concerns selection inside an existing biadditive pairing.
It does not identify a theta coefficient lattice with a later table
lattice or change the retained population and determinant rank.
-/

set_option autoImplicit false

namespace RHLean.Analysis.NativePairedCoefficientChoice

/-- The strong triangle inequality and invariance under negation force
the sum to attain the larger magnitude when the input magnitudes differ.
No multiplicativity or nonnegativity assumption is needed. -/
theorem add_eq_max_of_ne {A : Type*} [AddCommGroup A]
    (n : A → ℝ) (hneg : ∀ a, n (-a) = n a)
    (hadd : ∀ a b, n (a + b) ≤ max (n a) (n b))
    (a b : A) (hne : n a ≠ n b) :
    n (a + b) = max (n a) (n b) := by
  apply le_antisymm (hadd a b)
  rcases lt_or_gt_of_ne hne with hab | hba
  · rw [max_eq_right hab.le]
    have h : n b ≤ max (n a) (n (a + b)) := by
      simpa only [neg_add_cancel_left, hneg] using hadd (-a) (a + b)
    by_contra! hs
    exact (not_lt_of_ge h) (max_lt hab hs)
  · rw [max_eq_left hba.le]
    have h : n a ≤ max (n (a + b)) (n b) := by
      simpa only [add_neg_cancel_right, hneg] using hadd (a + b) (-b)
    by_contra! hs
    exact (not_lt_of_ge h) (max_lt hs hba)

/-- One of three additive choices attains both maxima. Ties at either
place are allowed, including in residue characteristic two. -/
theorem two_place_three_choice {A : Type*} [AddCommGroup A]
    (n₁ n₂ : A → ℝ)
    (hneg₁ : ∀ a, n₁ (-a) = n₁ a)
    (hadd₁ : ∀ a b, n₁ (a + b) ≤ max (n₁ a) (n₁ b))
    (hneg₂ : ∀ a, n₂ (-a) = n₂ a)
    (hadd₂ : ∀ a b, n₂ (a + b) ≤ max (n₂ a) (n₂ b))
    (a b : A) :
    ∃ c, (c = a ∨ c = b ∨ c = a + b) ∧
      n₁ c = max (n₁ a) (n₁ b) ∧
      n₂ c = max (n₂ a) (n₂ b) := by
  by_cases h₁ : n₁ a = n₁ b
  · by_cases h₂ : n₂ b ≤ n₂ a
    · refine ⟨a, Or.inl rfl, ?_, ?_⟩
      · simp only [h₁, max_self]
      · exact (max_eq_left h₂).symm
    · refine ⟨b, Or.inr (Or.inl rfl), ?_, ?_⟩
      · simp only [h₁, max_self]
      · exact (max_eq_right (le_of_lt (lt_of_not_ge h₂))).symm
  · by_cases h₂ : n₂ a = n₂ b
    · by_cases h₁' : n₁ b ≤ n₁ a
      · refine ⟨a, Or.inl rfl, ?_, ?_⟩
        · exact (max_eq_left h₁').symm
        · simp only [h₂, max_self]
      · refine ⟨b, Or.inr (Or.inl rfl), ?_, ?_⟩
        · exact (max_eq_right (le_of_lt (lt_of_not_ge h₁'))).symm
        · simp only [h₂, max_self]
    · exact ⟨a + b, Or.inr (Or.inr rfl),
        add_eq_max_of_ne n₁ hneg₁ hadd₁ a b h₁,
        add_eq_max_of_ne n₂ hneg₂ hadd₂ a b h₂⟩

/-- The magnitude hypotheses are supplied by any two additive maps into
nonarchimedean normed fields. The two target fields may differ. -/
theorem two_place_norm_choice {A K₁ K₂ : Type*} [AddCommGroup A]
    [NormedField K₁] [IsUltrametricDist K₁]
    [NormedField K₂] [IsUltrametricDist K₂]
    (j₁ : A →+ K₁) (j₂ : A →+ K₂) (a b : A) :
    ∃ c, (c = a ∨ c = b ∨ c = a + b) ∧
      ‖j₁ c‖ = max ‖j₁ a‖ ‖j₁ b‖ ∧
      ‖j₂ c‖ = max ‖j₂ a‖ ‖j₂ b‖ := by
  apply two_place_three_choice (fun c => ‖j₁ c‖) (fun c => ‖j₂ c‖)
  · intro c
    simp only [map_neg, norm_neg]
  · intro c d
    simpa only [map_add] using IsUltrametricDist.norm_add_le_max (j₁ c) (j₁ d)
  · intro c
    simp only [map_neg, norm_neg]
  · intro c d
    simpa only [map_add] using IsUltrametricDist.norm_add_le_max (j₂ c) (j₂ d)

/-- The common candidate remains in any predicate closed under addition.
In particular, the original integrality and qualified-test conditions
can be retained without changing the bound. -/
theorem two_place_norm_choice_of_add_closed {A K₁ K₂ : Type*} [AddCommGroup A]
    [NormedField K₁] [IsUltrametricDist K₁]
    [NormedField K₂] [IsUltrametricDist K₂]
    (j₁ : A →+ K₁) (j₂ : A →+ K₂)
    (P : A → Prop) (hP : ∀ a b, P a → P b → P (a + b))
    (a b : A) (ha : P a) (hb : P b) :
    ∃ c, P c ∧ (c = a ∨ c = b ∨ c = a + b) ∧
      ‖j₁ c‖ = max ‖j₁ a‖ ‖j₁ b‖ ∧
      ‖j₂ c‖ = max ‖j₂ a‖ ‖j₂ b‖ := by
  obtain ⟨c, hc, h₁, h₂⟩ := two_place_norm_choice j₁ j₂ a b
  refine ⟨c, ?_, hc, h₁, h₂⟩
  rcases hc with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hP a b ha hb

/-- First choose one section, then one coefficient functional. The same
resulting pair preserves the first original coefficient at the first
place and the second original coefficient at the second place.

Each selected entry is an original input or the sum of the two original
inputs. Thus integral and qualified-test submodules are preserved when
the original pairing is restricted to them. -/
theorem paired_coefficient_choice {L F C : Type*}
    [AddCommGroup L] [AddCommGroup F] [AddCommGroup C]
    (B : L →+ (F →+ C)) (n₁ n₂ : C → ℝ)
    (hneg₁ : ∀ c, n₁ (-c) = n₁ c)
    (hadd₁ : ∀ c d, n₁ (c + d) ≤ max (n₁ c) (n₁ d))
    (hneg₂ : ∀ c, n₂ (-c) = n₂ c)
    (hadd₂ : ∀ c d, n₂ (c + d) ≤ max (n₂ c) (n₂ d))
    (ℓ₁ ℓ₂ : L) (f₁ f₂ : F) :
    ∃ ℓ f, (ℓ = ℓ₁ ∨ ℓ = ℓ₂ ∨ ℓ = ℓ₁ + ℓ₂) ∧
      (f = f₁ ∨ f = f₂ ∨ f = f₁ + f₂) ∧
      n₁ (B ℓ₁ f₁) ≤ n₁ (B ℓ f) ∧
      n₂ (B ℓ₂ f₂) ≤ n₂ (B ℓ f) := by
  obtain ⟨f, hf, hf₁, hf₂⟩ := two_place_three_choice
    (fun x => n₁ (B ℓ₁ x)) (fun x => n₂ (B ℓ₂ x))
    (fun x => by simpa only [map_neg] using hneg₁ (B ℓ₁ x))
    (fun x y => by simpa only [map_add] using hadd₁ (B ℓ₁ x) (B ℓ₁ y))
    (fun x => by simpa only [map_neg] using hneg₂ (B ℓ₂ x))
    (fun x y => by simpa only [map_add] using hadd₂ (B ℓ₂ x) (B ℓ₂ y)) f₁ f₂
  obtain ⟨ℓ, hℓ, hℓ₁, hℓ₂⟩ := two_place_three_choice
    (fun x => n₁ (B x f)) (fun x => n₂ (B x f))
    (fun x => by
      simpa only [map_neg, AddMonoidHom.neg_apply] using hneg₁ (B x f))
    (fun x y => by
      simpa only [map_add, AddMonoidHom.add_apply] using hadd₁ (B x f) (B y f))
    (fun x => by
      simpa only [map_neg, AddMonoidHom.neg_apply] using hneg₂ (B x f))
    (fun x y => by
      simpa only [map_add, AddMonoidHom.add_apply] using hadd₂ (B x f) (B y f)) ℓ₁ ℓ₂
  refine ⟨ℓ, f, hℓ, hf, ?_, ?_⟩
  · calc
      n₁ (B ℓ₁ f₁) ≤ max (n₁ (B ℓ₁ f₁)) (n₁ (B ℓ₁ f₂)) := le_max_left _ _
      _ = n₁ (B ℓ₁ f) := hf₁.symm
      _ ≤ max (n₁ (B ℓ₁ f)) (n₁ (B ℓ₂ f)) := le_max_left _ _
      _ = n₁ (B ℓ f) := hℓ₁.symm
  · calc
      n₂ (B ℓ₂ f₂) ≤ max (n₂ (B ℓ₂ f₁)) (n₂ (B ℓ₂ f₂)) := le_max_right _ _
      _ = n₂ (B ℓ₂ f) := hf₂.symm
      _ ≤ max (n₂ (B ℓ₁ f)) (n₂ (B ℓ₂ f)) := le_max_right _ _
      _ = n₂ (B ℓ f) := hℓ₂.symm

end RHLean.Analysis.NativePairedCoefficientChoice
