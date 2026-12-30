import ClassicalFPP.UnitaryBlockCharacters
import ClassicalFPP.SectionThreeBoundary

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.UnitaryMatrixCoordinates

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)

/-- The noncentral-chain assertion of Lemma 3.3, using the external
statement for the standard U(p,q) pair and its actual block characters. -/
theorem signed_spectral_separation
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight)
    (hno : ∀ ε i j, ¬ F.DirectionalWitness d H ε i j)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (hallowed : ∀ x ∈ d.spectrum, x ≤ -h ∨ (-ℓ ≤ x ∧ x ≤ ℓ) ∨ h ≤ x)
    (hpositive : ∃ x ∈ d.spectrum, 0 < x) :
    (∀ x ∈ d.spectrum, h ≤ x) ∨ ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  exact F.signed_spectral_separation_of_unitary_signatures (h31 F C hC).1
    d H hd hchain hH (hC.2.2 d hd).1 hpos hno s hs hspectrum hℓ hgap hallowed hpositive

/-- The zero-chain assertion of Lemma 3.3 for the same standard data.
The exterior absence condition concerns only intervals beginning at a
block which reaches the upper endpoint. -/
theorem zero_chain_absolute_spectrum_bound
    (h32 : StandardUnitaryTheorem32Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (d : UnitaryBlockDatum p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight)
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
  have hboundary := h32 F C hC
  exact F.zero_chain_absolute_spectrum_bound hboundary.2.1 hboundary.2.2.1 d H
    hd hchain hH (hC.2.2 d hd).1 hpos hℓ havoid hcontents c hzero hvalues hcover hstep
    hnoInterior hnoExterior

end ClassicalFPP.UnitaryMatrixCoordinates
