import ClassicalFPP.ExternalUnitarySignatures
import ClassicalFPP.SectionThreeSpectral

noncomputable section

namespace ClassicalFPP.UnitarySignatureContext

open scoped TensorProduct

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- For a sorted enumeration of the actual signed spectrum, transferred
first-level positivity and the external fundamental-gap assertion exclude
an adjacent spectral difference greater than one. -/
theorem spectral_steps_le_one_of_no_directional_witness
    (hfund : F.FundamentalGapStatement) (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hlowest : F.IsLowest d d.lowestWeight) (hpos : F.PositiveOn d H d.lowestWeight)
    (hno : ∀ ε i j, ¬ F.DirectionalWitness d H ε i j)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x) :
    ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1 := by
  intro i
  have hle : s i.castSucc ≤ s i.succ := hs (by simp [Fin.le_iff_val_le_val])
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  by_contra hnot
  have hgap : d.HasGap (s i.castSucc) (s i.succ) := by
    refine ⟨lt_of_not_ge hnot,
      (hspectrum _).mpr ⟨i.castSucc, rfl⟩,
      (hspectrum _).mpr ⟨i.succ, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨j, rfl⟩ := (hspectrum x).mp hx
    by_cases hj : j ≤ i.castSucc
    · exact Or.inl (hs hj)
    · right
      apply hs
      have hj' : i.castSucc < j := lt_of_not_ge hj
      simp only [Fin.lt_iff_val_lt_val, Fin.val_castSucc] at hj'
      simp only [Fin.le_iff_val_le_val, Fin.val_succ]
      omega
  obtain ⟨ε, j, k, hw⟩ := hfund d H _ _ hd hchain hH hlowest hpos hgap
  exact hno ε j k hw

/-- The spectral-component conclusion of Lemma 3.3 for a specified unitary
chain. The external signature assertion and the absence of transferred
negative witnesses are explicit hypotheses. -/
theorem signed_spectral_separation_of_unitary_signatures
    (hfund : F.FundamentalGapStatement) (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hlowest : F.IsLowest d d.lowestWeight) (hpos : F.PositiveOn d H d.lowestWeight)
    (hno : ∀ ε i j, ¬ F.DirectionalWitness d H ε i j)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (hallowed : ∀ x ∈ d.spectrum, x ≤ -h ∨ (-ℓ ≤ x ∧ x ≤ ℓ) ∨ h ≤ x)
    (hpositive : ∃ x ∈ d.spectrum, 0 < x) :
    (∀ x ∈ d.spectrum, h ≤ x) ∨ ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  have hstep := F.spectral_steps_le_one_of_no_directional_witness
    hfund d H hd hchain hH hlowest hpos hno s hs hspectrum
  have hallowed' (i : Fin (n + 1)) :=
    hallowed (s i) ((hspectrum (s i)).mpr ⟨i, rfl⟩)
  have hpositive' : ∃ i, 0 < s i := by
    obtain ⟨x, hx, hp⟩ := hpositive
    obtain ⟨i, rfl⟩ := (hspectrum x).mp hx
    exact ⟨i, hp⟩
  rcases SectionThree.signed_spectral_separation s hℓ hgap hallowed' hstep hpositive'
      with hu | hm
  · left
    intro x hx
    obtain ⟨i, rfl⟩ := (hspectrum x).mp hx
    exact hu i
  · right
    intro x hx
    obtain ⟨i, rfl⟩ := (hspectrum x).mp hx
    exact hm i

end ClassicalFPP.UnitarySignatureContext
