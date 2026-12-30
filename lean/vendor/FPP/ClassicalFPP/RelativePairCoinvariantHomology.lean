import ClassicalFPP.RelativePairCoinvariantChainIso
import ClassicalFPP.RelativePairCoefficients

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  [EnoughProjectives (Representations.{u} P)]

/-- The coinvariants of any projective resolution compute compact relative Lie algebra homology. -/
def relativePairCoinvariantHomologyIso (Y : Representations.{u} P)
    (J : ProjectiveResolution Y) (n : ℕ) :
    (((coinvariantFunctor P).mapHomologicalComplex (.down ℕ)).obj J.complex).homology n ≅
      (compactPairRelativeChainComplex H P Q hP hi hB Y).homology n := by
  let J₀ := relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ Y l hl h₁
  let F := coinvariantFunctor P
  let e := relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y
  exact (J.isoLeftDerivedObj F n).symm ≪≫ J₀.isoLeftDerivedObj F n ≪≫
    HomologicalComplex.homologyMapIso e.symm n


set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The computation of compact relative homology commutes with coefficient morphisms
and their lifts to projective resolutions. -/
theorem relativePairCoinvariantHomologyIso_naturality {Y Y' : Representations.{u} P}
    (f : Y ⟶ Y') (J : ProjectiveResolution Y) (J' : ProjectiveResolution Y')
    (ψ : ProjectiveResolution.Hom J J' f) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((coinvariantFunctor P).mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.hom) n ≫
      (relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁ Y' J' n).hom =
    (relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁ Y J n).hom ≫
      HomologicalComplex.homologyMap (compactPairRelativeCoefficientChainMap H P Q hP hi hB f) n := by
  let F := coinvariantFunctor P
  let Fc := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let E := relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ Y l hl h₁
  let E' := relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ Y' l hl h₁
  let ψ₀ := relativePairArbitraryResolutionHom H P Q hP hi hB hinc hder hQ Y f l hl h₁
  let e := relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y
  let e' := relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ Y'
  let a := compactPairRelativeCoefficientChainMap H P Q hP hi hB f
  let b := relativePairTensorCoinvariantChainMap H P Q hP hi hB hinc hder Y f
  have hψ {U U' : Representations.{u} P} {v : U ⟶ U'} {A : ProjectiveResolution U}
      {A' : ProjectiveResolution U'} (s : ProjectiveResolution.Hom A A' v) :
      s.hom.f 0 ≫ A'.π.f 0 = A.π.f 0 ≫ v :=
    s.hom_f_zero_comp_π_f_zero.trans
      (congrArg (fun w : U ⟶ U' ↦ A.π.f 0 ≫ w) (ChainComplex.single₀_map_f_zero v))
  have hJ : HomologicalComplex.homologyMap (Fc.map ψ.hom) n ≫ (J'.isoLeftDerivedObj F n).inv =
      (J.isoLeftDerivedObj F n).inv ≫ (F.leftDerived n).map f :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f J J' ψ.hom (hψ ψ) F n).symm
  have hE : (F.leftDerived n).map f ≫ (E'.isoLeftDerivedObj F n).hom =
      (E.isoLeftDerivedObj F n).hom ≫ HomologicalComplex.homologyMap b n :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality f E E' ψ₀.hom (hψ ψ₀) F n
  have hc : a ≫ e'.hom = e.hom ≫ b :=
    relativePairTensorCoinvariantChainIso_naturality H P Q hP hi hB hinc hder hQ Y f
  have hc' : b ≫ e'.inv = e.inv ≫ a := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hC : HomologicalComplex.homologyMap b n ≫ HomologicalComplex.homologyMap e'.inv n =
      HomologicalComplex.homologyMap e.inv n ≫ HomologicalComplex.homologyMap a n :=
    (HomologicalComplex.homologyMap_comp b e'.inv n).symm.trans
      ((congrArg (fun k ↦ HomologicalComplex.homologyMap k n) hc').trans
        (HomologicalComplex.homologyMap_comp e.inv a n))
  change HomologicalComplex.homologyMap (Fc.map ψ.hom) n ≫ (J'.isoLeftDerivedObj F n).inv ≫
      (E'.isoLeftDerivedObj F n).hom ≫ HomologicalComplex.homologyMap e'.inv n =
    ((J.isoLeftDerivedObj F n).inv ≫ (E.isoLeftDerivedObj F n).hom ≫
      HomologicalComplex.homologyMap e.inv n) ≫ HomologicalComplex.homologyMap a n
  simp only [Category.assoc, reassoc_of% hJ, reassoc_of% hE, hC]

end ClassicalFPP.LieCochain
