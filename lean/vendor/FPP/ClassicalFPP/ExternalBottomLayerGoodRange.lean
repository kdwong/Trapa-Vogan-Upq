import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.HermitianFormRestriction

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
open ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  {X Y : Representations.{u} P} (γ : PairConjugation P)

/-- Unitarizability is invariant under an isomorphism of algebraic joint modules. -/
theorem isUnitarizable_iff_of_iso (e : X ≅ Y) :
    X.IsUnitarizable γ ↔ Y.IsUnitarizable γ := by
  constructor
  · rintro ⟨H, hpos⟩
    refine ⟨H.pullback e.inv, fun v hv ↦ ?_⟩
    change 0 < (H.toForm (linearMap e.inv v) (linearMap e.inv v)).re
    apply hpos
    intro hz
    apply hv
    have h := congrArg (linearMap e.hom) hz
    have h' : linearMap (e.inv ≫ e.hom) v = 0 := by
      simpa only [linearMap_comp, LinearMap.comp_apply, map_zero] using h
    simpa only [e.inv_hom_id, linearMap_id, LinearMap.id_apply] using h'
  · rintro ⟨H, hpos⟩
    refine ⟨H.pullback e.hom, fun v hv ↦ ?_⟩
    change 0 < (H.toForm (linearMap e.hom v) (linearMap e.hom v)).re
    apply hpos
    intro hz
    apply hv
    have h := congrArg (linearMap e.inv) hz
    have h' : linearMap (e.hom ≫ e.inv) v = 0 := by
      simpa only [linearMap_comp, LinearMap.comp_apply, map_zero] using h
    simpa only [e.hom_inv_id, linearMap_id, LinearMap.id_apply] using h'

end ClassicalFPP.Representations

namespace ClassicalFPP.ABPTV.BottomLayerSubquotient

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {Z : Representations.{u} Q.leviPair} {X : Langlands.HarishChandra.HC.{u} ρX.pair}

/-- When induction is irreducible, an isomorphism with the prescribed
constituent makes the whole induced module a selected realization. -/
def ofIso (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Q.rightCohomologicalInduction Q.degree Z) :
    BottomLayerSubquotient Q Z X where
  source := Q.rightCohomologicalInduction Q.degree Z
  inclusion := 𝟙 _
  quotient := e.inv
  injective := by
    intro v w h
    simpa only [Representations.linearMap_id, LinearMap.id_apply] using h
  surjective := by
    intro x
    refine ⟨Representations.linearMap e.hom x, ?_⟩
    have h := congrArg (fun f ↦ Representations.linearMap f x) e.hom_inv_id
    simpa only [Representations.linearMap_comp, LinearMap.comp_apply,
      Representations.linearMap_id, LinearMap.id_apply] using h

/-- Every vector in the induced bottom layer survives in the selected
constituent when the induced module is irreducible. -/
theorem bottomLayerImage_contains_ofIso
    (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Q.rightCohomologicalInduction Q.degree Z)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hB : AlgebraicPointsSeparate B) :
    (LinearMap.range (Representations.linearMap
      (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))).map
        (Representations.linearMap e.inv) ≤
      (ofIso e).bottomLayerImage hC hB := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := hv
  change w ∈ LinearMap.range (Representations.linearMap
    (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) at hw
  refine ⟨w, ?_, rfl⟩
  change Representations.linearMap (𝟙 (Q.rightCohomologicalInduction Q.degree Z)) w ∈
    LinearMap.range (Representations.linearMap
      (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))
  simpa only [Representations.linearMap_id, LinearMap.id_apply] using hw

/-- Thus the selected bottom layer is precisely the transported induced
bottom layer in the irreducible case. -/
theorem bottomLayerImage_ofIso
    (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Q.rightCohomologicalInduction Q.degree Z)
    (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hB : AlgebraicPointsSeparate B) :
    (ofIso e).bottomLayerImage hC hB =
      (LinearMap.range (Representations.linearMap
        (Q.rightCohomologicalInductionBottomLayerMap hC Z hB))).map
          (Representations.linearMap e.inv) := by
  apply le_antisymm
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := hv
    refine ⟨w, ?_, rfl⟩
    change Representations.linearMap (𝟙 (Q.rightCohomologicalInduction Q.degree Z)) w ∈
      LinearMap.range (Representations.linearMap
        (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) at hw
    change w ∈ LinearMap.range (Representations.linearMap
      (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)) at hw
    exact hw
  · exact bottomLayerImage_contains_ofIso e hC hB

/-- If the normalized middle-degree induction is irreducible, its selected
irreducible subquotient admits a realization by the whole induced module. -/
theorem exists_of_irreducible_induction
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hI : (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible)
    (hselected : Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      (Q.rightCohomologicalInduction Q.degree Z)) :
    Nonempty (BottomLayerSubquotient Q Z X) := by
  have hX' : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible := hX
  obtain ⟨e⟩ := SectionThree.nonempty_iso_of_irreducible_subquotient hX' hI hselected
  exact ⟨ofIso e⟩

/-- When the induction is irreducible, the prescribed constituent is
unitarizable precisely when the induced module is unitarizable. -/
theorem unitarizable_iff_of_irreducible_induction
    (γ : PairConjugation P.pairCoordinates)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hI : (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible)
    (hselected : Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      (Q.rightCohomologicalInduction Q.degree Z)) :
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsUnitarizable γ ↔
      (Q.rightCohomologicalInduction Q.degree Z).IsUnitarizable γ := by
  have hX' : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible := hX
  obtain ⟨e⟩ := SectionThree.nonempty_iso_of_irreducible_subquotient hX' hI hselected
  exact Representations.isUnitarizable_iff_of_iso γ e

/-- Failure of unitarizability also passes between the irreducible induced
module and its prescribed selected constituent. -/
theorem nonunitarizable_iff_of_irreducible_induction
    (γ : PairConjugation P.pairCoordinates)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (hI : (Q.rightCohomologicalInduction Q.degree Z).IsIrreducible)
    (hselected : Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      (Q.rightCohomologicalInduction Q.degree Z)) :
    (¬ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsUnitarizable γ) ↔
      ¬ (Q.rightCohomologicalInduction Q.degree Z).IsUnitarizable γ :=
  not_congr (unitarizable_iff_of_irreducible_induction γ hX hI hselected)

end ClassicalFPP.ABPTV.BottomLayerSubquotient
