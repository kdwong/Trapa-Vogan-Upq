import ClassicalFPP.SectionFourTransfer

noncomputable section
open scoped Classical

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (μ : Fin n → ℤ)

def originalPositiveContentLevels : Finset ℝ :=
  (Finset.univ.image (fun i ↦ |signedContent μ i|)).filter (0 < ·)

abbrev OriginalContentLevels := {a : ℝ // a ∈ originalPositiveContentLevels μ}

abbrev OriginalZeroContentAxes := {i : Fin n // signedContent μ i = 0}

abbrev OriginalContentLevelAxes (a : OriginalContentLevels μ) :=
  {i : Fin n // |signedContent μ i| = a.val}

abbrev OriginalPositiveContentAxes (a : OriginalContentLevels μ) :=
  {i : Fin n // signedContent μ i = a.val}

abbrev OriginalNegativeContentAxes (a : OriginalContentLevels μ) :=
  {i : Fin n // signedContent μ i = -a.val}

theorem originalContentLevel_positive (a : OriginalContentLevels μ) : 0 < a.val :=
  (Finset.mem_filter.mp a.property).2

theorem originalContentLevel_axis_ne_zero (a : OriginalContentLevels μ)
    (i : OriginalContentLevelAxes μ a) : signedContent μ i.val ≠ 0 := by
  intro h
  have hz : a.val = 0 := by rw [← i.property, h, abs_zero]
  exact (ne_of_gt (originalContentLevel_positive μ a)) hz

def originalContentLevelSign (a : OriginalContentLevels μ) (i : OriginalContentLevelAxes μ a) : ℝ :=
  if 0 < signedContent μ i.val then 1 else -1

theorem originalContentLevelSign_square (a : OriginalContentLevels μ)
    (i : OriginalContentLevelAxes μ a) :
    originalContentLevelSign μ a i * originalContentLevelSign μ a i = 1 := by
  by_cases h : 0 < signedContent μ i.val <;> simp [originalContentLevelSign, h]

theorem originalContentLevelSign_mul_level (a : OriginalContentLevels μ)
    (i : OriginalContentLevelAxes μ a) :
    originalContentLevelSign μ a i * a.val = signedContent μ i.val := by
  by_cases h : 0 < signedContent μ i.val
  · rw [originalContentLevelSign, if_pos h, one_mul]
    exact i.property.symm.trans (abs_of_pos h)
  · rw [originalContentLevelSign, if_neg h, neg_one_mul]
    have he := i.property
    rw [abs_of_nonpos (le_of_not_gt h)] at he
    linarith

private def originalContentAxisMap :
    OriginalZeroContentAxes μ ⊕ (Σ a : OriginalContentLevels μ, OriginalContentLevelAxes μ a) →
      Fin n
  | .inl i => i.val
  | .inr ⟨a, i⟩ => i.val

private theorem originalContentAxisMap_bijective : Function.Bijective (originalContentAxisMap μ) := by
  constructor
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Subtype.ext h)
      | inr t =>
        obtain ⟨a, j⟩ := t
        change i.val = j.val at h
        exact False.elim ((originalContentLevel_axis_ne_zero μ a j)
          ((congrArg (signedContent μ) h).symm.trans i.property))
    | inr t =>
      obtain ⟨a, i⟩ := t
      cases y with
      | inl j =>
        change i.val = j.val at h
        exact False.elim ((originalContentLevel_axis_ne_zero μ a i)
          ((congrArg (signedContent μ) h).trans j.property))
      | inr t =>
        obtain ⟨b, j⟩ := t
        change i.val = j.val at h
        have hab : a = b := Subtype.ext
          (i.property.symm.trans ((congrArg (fun k ↦ |signedContent μ k|) h).trans j.property))
        cases hab
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
  · intro i
    by_cases hi : signedContent μ i = 0
    · exact ⟨.inl ⟨i, hi⟩, rfl⟩
    · have ha : |signedContent μ i| ∈ originalPositiveContentLevels μ := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, abs_pos.mpr hi⟩
      exact ⟨.inr ⟨⟨|signedContent μ i|, ha⟩, ⟨i, rfl⟩⟩, rfl⟩

/-- The full original index partition retains every zero axis and
every positive absolute-content level, with no omitted coordinates. -/
def originalContentAxisEquiv :
    OriginalZeroContentAxes μ ⊕ (Σ a : OriginalContentLevels μ, OriginalContentLevelAxes μ a) ≃ Fin n :=
  Equiv.ofBijective (originalContentAxisMap μ) (originalContentAxisMap_bijective μ)

theorem originalContentAxisEquiv_zero (i : OriginalZeroContentAxes μ) :
    originalContentAxisEquiv μ (.inl i) = i.val := rfl

theorem originalContentAxisEquiv_level (a : OriginalContentLevels μ)
    (i : OriginalContentLevelAxes μ a) :
    originalContentAxisEquiv μ (.inr ⟨a, i⟩) = i.val := rfl

theorem originalContentAxisEquiv_content (i : OriginalZeroContentAxes μ ⊕
    (Σ a : OriginalContentLevels μ, OriginalContentLevelAxes μ a)) :
    signedContent μ (originalContentAxisEquiv μ i) =
      Sum.elim (fun _ ↦ 0)
        (fun t : Σ a : OriginalContentLevels μ, OriginalContentLevelAxes μ a ↦
          originalContentLevelSign μ t.1 t.2 * t.1.val) i := by
  cases i with
  | inl i => exact i.property
  | inr t => exact (originalContentLevelSign_mul_level μ t.1 t.2).symm

private def originalContentRowMap (a : OriginalContentLevels μ) :
    OriginalPositiveContentAxes μ a ⊕ OriginalNegativeContentAxes μ a → OriginalContentLevelAxes μ a
  | .inl i => ⟨i.val, by rw [i.property, abs_of_pos (originalContentLevel_positive μ a)]⟩
  | .inr i => ⟨i.val, by rw [i.property, abs_neg, abs_of_pos (originalContentLevel_positive μ a)]⟩

private theorem originalContentRowMap_bijective (a : OriginalContentLevels μ) :
    Function.Bijective (originalContentRowMap μ a) := by
  constructor
  · intro x y h
    have hv := congrArg Subtype.val h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Subtype.ext hv)
      | inr j =>
        have he : a.val = -a.val := i.property.symm.trans ((congrArg (signedContent μ) hv).trans j.property)
        have hp := originalContentLevel_positive μ a
        linarith
    | inr i =>
      cases y with
      | inl j =>
        have he : -a.val = a.val := i.property.symm.trans ((congrArg (signedContent μ) hv).trans j.property)
        have hp := originalContentLevel_positive μ a
        linarith
      | inr j => exact congrArg Sum.inr (Subtype.ext hv)
  · intro i
    by_cases hi : 0 ≤ signedContent μ i.val
    · refine ⟨.inl ⟨i.val, ?_⟩, Subtype.ext rfl⟩
      exact (abs_of_nonneg hi).symm.trans i.property
    · refine ⟨.inr ⟨i.val, ?_⟩, Subtype.ext rfl⟩
      have he := i.property
      rw [abs_of_neg (lt_of_not_ge hi)] at he
      linarith

/-- Within each original positive level, the two signature rows are
the literal positive and negative content axes. -/
def originalContentRowEquiv (a : OriginalContentLevels μ) :
    OriginalPositiveContentAxes μ a ⊕ OriginalNegativeContentAxes μ a ≃ OriginalContentLevelAxes μ a :=
  Equiv.ofBijective (originalContentRowMap μ a) (originalContentRowMap_bijective μ a)

theorem originalPositiveContentAxes_site_pos (a : OriginalContentLevels μ)
    (i : OriginalPositiveContentAxes μ a) : 0 < site μ i.val := by
  by_contra h
  have hc := signedContent_of_nonpos μ i.val (le_of_not_gt h)
  have hn : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i.val).natAbs := le_max_left _ _
  have hp := originalContentLevel_positive μ a
  rw [i.property] at hc
  linarith

theorem originalNegativeContentAxes_site_neg (a : OriginalContentLevels μ)
    (i : OriginalNegativeContentAxes μ a) : site μ i.val < 0 := by
  by_contra h
  have hc := signedContent_of_nonneg μ i.val (le_of_not_gt h)
  have hn : 0 ≤ splitSymplecticContent (absoluteSites μ) (site μ i.val).natAbs := le_max_left _ _
  have hp := originalContentLevel_positive μ a
  rw [i.property] at hc
  linarith

end ClassicalFPP.SectionFour
