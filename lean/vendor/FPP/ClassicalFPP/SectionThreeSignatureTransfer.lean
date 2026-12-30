import AlgebraicFPP.Symplectic.Form
import ClassicalFPP.SectionThreeStandardUnitary
import ClassicalFPP.SectionThreeDeformation
import ClassicalFPP.CompactTypeExistence

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP

universe u

/-- Positive block contents give a positive signed spectral coordinate,
including when a block has no paired exponents. -/
theorem UnitaryBlockDatum.exists_positive_spectral_coordinate {p q : ℕ}
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (hn : 0 < d.length)
    (hcontents : ∀ k, 0 < (d.block k).content) :
    ∃ x ∈ d.spectrum, 0 < x := by
  let k : Fin d.length := ⟨0, hn⟩
  let b := d.block k
  by_cases hm : 0 < min b.topSize b.bottomSize
  · let t : Fin (min b.topSize b.bottomSize) := ⟨0, hm⟩
    exact ⟨b.content + b.exponent t, ⟨k, Or.inl ⟨t, Or.inl rfl⟩⟩,
      add_pos_of_pos_of_nonneg (hcontents k) ((hd.1 k).2.2.2 t)⟩
  · have hzero : min b.topSize b.bottomSize = 0 := by omega
    have hne : b.topSize ≠ b.bottomSize := by
      intro heq
      rw [heq, Nat.min_self] at hzero
      have hnonempty : 0 < b.topSize + b.bottomSize := (hd.1 k).1
      omega
    exact ⟨b.content, ⟨k, Or.inr ⟨hne, rfl⟩⟩, hcontents k⟩

variable {A₀ g A₁ g₁ : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℂ g]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {P₁ : CartanPair A₁ g₁} [ρX : P₁.pairCoordinates.Presentation]
  {p q : ℕ} (F : UnitarySignatureContext P p q)
  (d : UnitaryBlockDatum p q)
  (H : (F.representation d).InvariantHermitianForm F.conjugation)
  (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
  (X : Langlands.HarishChandra.HC.{u} ρX.pair) (D : CompactWeightData P₁) (HX : ABPTV.InvariantHermitianForm (P := P₁) ρX X)

/-- A bottom-layer comparison on the lowest type and one prescribed
directional type. The two ambient types belong to the actual first
noncompact level, and both form comparisons have the same nonzero scale.
This is the transfer hypothesis of Lemma 3.3; Theorem 2.3 is not proved here. -/
structure DirectionalBottomLayerComparison where
  lowestType : CompactType A₁
  witnessType : CompactType A₁
  lowest : D.IsLowest (ABPTV.inCoordinates (P := P₁.pairCoordinates) ρX X).coaction lowestType
  neighbor : D.IsNeighbor lowestType witnessType
  map : (F.representation d).V →ₗ[ℂ] X.obj.V
  scale : ℝ
  scale_ne : scale ≠ 0
  lowestImage : ∀ hμ v, v ∈ F.weightSpace d d.lowestWeight hμ →
    map v ∈ lowestType.isotypic (ABPTV.inCoordinates (P := P₁.pairCoordinates) ρX X).coaction
  witnessImage : ∀ hτ v, v ∈ F.weightSpace d (d.lowestWeight.shift ε i j) hτ →
    map v ∈ witnessType.isotypic (ABPTV.inCoordinates (P := P₁.pairCoordinates) ρX X).coaction
  lowestForm : ∀ hμ v, v ∈ F.weightSpace d d.lowestWeight hμ →
    (HX.toForm (map v) (map v)).re = scale * (H.toForm v v).re
  witnessForm : ∀ hτ v, v ∈ F.weightSpace d (d.lowestWeight.shift ε i j) hτ →
    (HX.toForm (map v) (map v)).re = scale * (H.toForm v v).re

namespace UnitarySignatureContext

/-- Hypothesis 2.2 excludes a directional witness which admits the
specified bottom-layer comparison. The scale may have either sign. -/
theorem no_directional_witness_of_positive_comparison
    (T : DirectionalBottomLayerComparison F d H ε i j X D HX)
    (hpos : F.PositiveOn d H d.lowestWeight)
    (hXpos : HX.PositiveOnFirstNoncompactLevel D) :
    ¬ F.DirectionalWitness d H ε i j := by
  rintro ⟨⟨hτ, v, hv, hnegative⟩, _⟩
  obtain ⟨hμ, hocc, hpositive⟩ := hpos
  let U := F.weightSpace d d.lowestWeight hμ
  have hUn : Nontrivial U :=
    (F.compactType d.lowestWeight hμ).isotypic_nontrivial_of_occurs
      (F.representation d).coaction hocc
  letI := hUn
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hu0 : u.val ≠ 0 := fun hz ↦ hu (Subtype.ext hz)
  have hindef := SectionThree.first_level_indefinite_of_bottom_layer_witnesses
    X D HX T.lowestType T.witnessType T.lowest T.neighbor H.toForm
    U (F.weightSpace d (d.lowestWeight.shift ε i j) hτ) T.map
    (T.lowestImage hμ) (T.witnessImage hτ) T.scale T.scale_ne
    (T.lowestForm hμ) (T.witnessForm hτ)
    ⟨u.val, u.property, hpositive u.val u.property hu0⟩ ⟨v, hv, hnegative⟩
  obtain ⟨_, _, w, hw, _, hwneg⟩ := hindef
  have hw0 : w ≠ 0 := by
    intro hz
    simpa only [hz, map_zero, LinearMap.zero_apply, Complex.zero_re, lt_self_iff_false]
      using hwneg
  exact lt_asymm (hXpos w hw hw0) hwneg

end UnitarySignatureContext

namespace UnitaryMatrixCoordinates

variable {F d H ε i j X D HX}
  (C : UnitaryMatrixCoordinates F)

/-- The first assertion of Lemma 3.3 under Hypothesis 2.2 and transfer of
both directions. The external unitary theorem has its standard matrix
and infinitesimal-character interpretation. -/
theorem signed_spectral_separation_of_bottom_layer_transfer
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (transfer : ∀ ε i j, DirectionalBottomLayerComparison F d H ε i j X D HX)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hgap : 1 < h - ℓ)
    (hallowed : ∀ x ∈ d.spectrum, x ≤ -h ∨ (-ℓ ≤ x ∧ x ≤ ℓ) ∨ h ≤ x)
    (hcontents : ∀ k, 0 < (d.block k).content) :
    (∀ x ∈ d.spectrum, h ≤ x) ∨ ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  have hpositive := d.exists_positive_spectral_coordinate hd hchain.1 hcontents
  apply C.signed_spectral_separation h31 hC d H hd hchain hH hpos
    (fun ε i j ↦ F.no_directional_witness_of_positive_comparison d H ε i j X D HX
      (transfer ε i j) hpos hXpos) s hs hspectrum hℓ hgap hallowed hpositive

/-- The zero-chain assertion of Lemma 3.3. Transfer is required only for
the specified interior and exterior witnesses; exterior intervals begin
at a block reaching the upper endpoint. -/
theorem zero_chain_absolute_bound_of_bottom_layer_transfer
    (h32 : StandardUnitaryTheorem32Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (havoid : d.AvoidsGap ℓ h)
    (hcontents : ∀ k, 0 ≤ (d.block k).content)
    {n : ℕ} (c : Fin (n + 1) → ℝ) (hzero : c 0 = 0)
    (hvalues : ∀ i, c i = 0 ∨ ∃ k, c i = (d.block k).content)
    (hcover : ∀ k, ∃ i, c i = (d.block k).content)
    (hstep : ∀ i : Fin n, c i.succ - c i.castSucc ≤ 1)
    (interior : ∀ t ε i j,
      ℓ < (d.block t).content → (d.block t).content < h →
      d.topBlock i = t → d.bottomBlock j = t → d.lowestWeight.DirectionalStrict ε i j →
        DirectionalBottomLayerComparison F d H ε i j X D HX)
    (exterior : ∀ a b ε i j, d.Reaches a h → a ≤ b →
      d.IsSemisphericalOn a b ε → d.IsChainDirection a b ε i j →
      d.lowestWeight.DirectionalStrict ε i j →
        DirectionalBottomLayerComparison F d H ε i j X D HX) :
    ∀ x ∈ d.spectrum, |x| ≤ ℓ := by
  apply C.zero_chain_absolute_spectrum_bound h32 hC d H hd hchain hH hpos hℓ havoid
    hcontents c hzero hvalues hcover hstep
  · intro t ε i j htℓ hth hi hj hstrict
    exact F.no_directional_witness_of_positive_comparison d H ε i j X D HX
      (interior t ε i j htℓ hth hi hj hstrict) hpos hXpos
  · intro a b ε i j ha hab hsemi hdir hstrict
    exact F.no_directional_witness_of_positive_comparison d H ε i j X D HX
      (exterior a b ε i j ha hab hsemi hdir hstrict) hpos hXpos

end UnitaryMatrixCoordinates
end ClassicalFPP
