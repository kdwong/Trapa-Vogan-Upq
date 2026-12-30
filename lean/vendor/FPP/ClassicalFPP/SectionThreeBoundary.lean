import ClassicalFPP.SectionThreeGapTransfer

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.UnitarySignatureContext

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q)

/-- The zero-chain assertion of Lemma 3.3. The two absence hypotheses
refer only to the boundary witnesses promised by Theorem 3.2. In particular,
the exterior hypothesis is used only on intervals beginning at a block that
reaches h; blocks whose upper endpoint is at most ℓ are never required there. -/
theorem zero_chain_absolute_spectrum_bound
    (hinterior : F.InteriorBoundaryStatement) (hexterior : F.ExteriorBoundaryStatement)
    (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hlowest : F.IsLowest d d.lowestWeight) (hpos : F.PositiveOn d H d.lowestWeight)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (havoid : d.AvoidsGap ℓ h)
    (hcontents : ∀ k, 0 ≤ (d.block k).content)
    {n : ℕ} (c : Fin (n + 1) → ℝ) (hzero : c 0 = 0)
    (hvalues : ∀ i, c i = 0 ∨ ∃ k, c i = (d.block k).content)
    (hcover : ∀ k, ∃ i, c i = (d.block k).content)
    (hstep : ∀ i : Fin n, c i.succ - c i.castSucc ≤ 1)
    (hnoInterior : ∀ t ε i j,
      ℓ < (d.block t).content → (d.block t).content < h →
      d.topBlock i = t → d.bottomBlock j = t →
      d.lowestWeight.DirectionalStrict ε i j → ¬ F.DirectionalWitness d H ε i j)
    (hnoExterior : ∀ a b ε i j, d.Reaches a h → a ≤ b →
      d.IsSemisphericalOn a b ε → d.IsChainDirection a b ε i j →
      d.lowestWeight.DirectionalStrict ε i j → ¬ F.DirectionalWitness d H ε i j) :
    ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  have hcenter (k : Fin d.length) : (d.block k).content ≤ ℓ ∨ h ≤ (d.block k).content := by
    by_contra hn
    have hl : ℓ < (d.block k).content := lt_of_not_ge (fun hp ↦ hn (Or.inl hp))
    have hh : (d.block k).content < h := lt_of_not_ge (fun hp ↦ hn (Or.inr hp))
    obtain ⟨t, ε, i, j, _, htl, hth, hti, htj, hstrict, hw⟩ :=
      hinterior d k H ℓ h hd hchain hH hlowest hpos havoid hl hh
    exact hnoInterior t ε i j htl hth hti htj hstrict hw
  have hallowed (i : Fin (n + 1)) : c i ≤ ℓ ∨ h ≤ c i := by
    rcases hvalues i with hi | ⟨k, hi⟩
    · rw [hi]
      exact Or.inl hℓ
    · rw [hi]
      exact hcenter k
  have hall := SectionThree.zero_chain_contents_le c hℓ havoid.1 hzero hallowed hstep
  have hle (k : Fin d.length) : (d.block k).content ≤ ℓ := by
    obtain ⟨i, hi⟩ := hcover k
    exact hi ▸ hall i
  have hnoreach (a : Fin d.length) : ¬ d.Reaches a h := by
    intro ha
    obtain ⟨a', b, ε, i, j, ha', hab, hsemi, hdir, hstrict, hw⟩ :=
      hexterior d H ℓ h hd hchain hH hlowest hpos havoid hle ⟨a, ha⟩
    exact hnoExterior a' b ε i j ha' hab hsemi hdir hstrict hw
  intro x hx
  obtain ⟨k, hk⟩ := hx
  rcases hk with ⟨i, rfl | rfl⟩ | ⟨_, rfl⟩
  · have hupper : (d.block k).content + (d.block k).exponent i ≤ ℓ := by
      rcases havoid.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩ with hu | hu
      · exact hu
      · exact False.elim (hnoreach k ⟨i, hu⟩)
    exact (SectionThree.positive_block_absolute_bound (hcontents k) ((hd.1 k).2.2.2 i) hupper).1
  · have hupper : (d.block k).content + (d.block k).exponent i ≤ ℓ := by
      rcases havoid.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩ with hu | hu
      · exact hu
      · exact False.elim (hnoreach k ⟨i, hu⟩)
    exact (SectionThree.positive_block_absolute_bound (hcontents k) ((hd.1 k).2.2.2 i) hupper).2
  · rw [abs_of_nonneg (hcontents k)]
    exact hle k

end ClassicalFPP.UnitarySignatureContext
