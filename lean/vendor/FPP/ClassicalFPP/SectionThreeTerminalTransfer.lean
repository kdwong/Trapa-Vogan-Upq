import AlgebraicFPP.Symplectic.Form
import ClassicalFPP.SectionThreeSignatureTransfer
import ClassicalFPP.SectionThreeGoodRangeRealization

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.UnitaryMatrixCoordinates

universe u

variable {A₀ g A₁ g₁ : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℂ g]
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁]
  
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {P₁ : CartanPair A₁ g₁} [ρX : P₁.pairCoordinates.Presentation]
  {p q : ℕ} {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)
  {d : UnitaryBlockDatum p q}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}
  {X : Langlands.HarishChandra.HC.{u} ρX.pair} {D : CompactWeightData P₁} {HX : ABPTV.InvariantHermitianForm (P := P₁) ρX X}

/-- Hypothesis 2.2 and the transferred fundamental-gap assertion bound
the adjacent differences in the actual sorted signed spectrum. -/
theorem spectral_steps_le_one_of_bottom_layer_transfer
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (transfer : ∀ ε i j, DirectionalBottomLayerComparison F d H ε i j X D HX)
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x) :
    ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1 := by
  exact F.spectral_steps_le_one_of_no_directional_witness (h31 F C hC).1
    d H hd hchain hH (hC.2.2 d hd).1 hpos
    (fun ε i j ↦ F.no_directional_witness_of_positive_comparison d H ε i j X D HX
      (transfer ε i j) hpos hXpos) s hs hspectrum

/-- The type B terminal violation forces positivity on each transferred
fundamental unitary chain of positive contents. The absolute coordinates
may belong to a larger ambient root system. -/
theorem terminal_typeB_positive_of_bottom_layer_transfer
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (transfer : ∀ ε i j, DirectionalBottomLayerComparison F d H ε i j X D HX)
    (hcontents : ∀ k, 0 < (d.block k).content)
    {n r : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x)
    (a : Fin (r + 1) → ℝ) (ha : Antitone a)
    (hterminal : 1 < 2 * a (Fin.last r))
    (coordinate : Fin (n + 1) → Fin (r + 1))
    (habs : ∀ j, |s j| = a (coordinate j)) :
    ∀ j, 0 < s j := by
  have hbound (j : Fin (n + 1)) : a (Fin.last r) ≤ |s j| := by
    rw [habs]
    exact ha (Fin.le_last _)
  apply SectionThree.terminal_chain_positive s
  · intro j hz
    have := hbound j
    simp only [hz, abs_zero] at this
    linarith
  · intro j k _
    have := hbound j
    have := hbound k
    linarith
  · exact C.spectral_steps_le_one_of_bottom_layer_transfer
      h31 hC hd hchain hH hpos hXpos transfer s hs hspectrum
  · obtain ⟨x, hx, hp⟩ := d.exists_positive_spectral_coordinate hd hchain.1 hcontents
    obtain ⟨j, rfl⟩ := (hspectrum x).mp hx
    exact ⟨j, hp⟩

/-- The type D terminal violation uses the two smallest ambient absolute
coordinates. Distinct entries of the chain occupy distinct ambient positions. -/
theorem terminal_typeD_positive_of_bottom_layer_transfer
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P) (hC : C.IsStandard)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (transfer : ∀ ε i j, DirectionalBottomLayerComparison F d H ε i j X D HX)
    (hcontents : ∀ k, 0 < (d.block k).content)
    {n r : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x)
    (a : Fin (r + 2) → ℝ) (ha : Antitone a) (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    (coordinate : Fin (n + 1) → Fin (r + 2)) (hcoordinate : Function.Injective coordinate)
    (habs : ∀ j, |s j| = a (coordinate j)) :
    ∀ j, 0 < s j := by
  apply SectionThree.terminal_chain_positive s
  · intro j hz
    have := hnonzero (coordinate j)
    rw [← habs, hz, abs_zero] at this
    exact lt_irrefl _ this
  · intro j k hjk
    rw [habs, habs]
    exact hterminal.trans_le (SectionThree.two_smallest_sum_le a ha _ _
      (fun he ↦ hjk (hcoordinate he)))
  · exact C.spectral_steps_le_one_of_bottom_layer_transfer
      h31 hC hd hchain hH hpos hXpos transfer s hs hspectrum
  · obtain ⟨x, hx, hp⟩ := d.exists_positive_spectral_coordinate hd hchain.1 hcontents
    obtain ⟨j, rfl⟩ := (hspectrum x).mp hx
    exact ⟨j, hp⟩

end ClassicalFPP.UnitaryMatrixCoordinates
