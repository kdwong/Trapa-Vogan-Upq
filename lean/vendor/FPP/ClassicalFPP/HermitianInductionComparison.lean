import ClassicalFPP.ConjugateCompactRestriction
import ClassicalFPP.DualInductionComparison
import ClassicalFPP.HermitianDualSelfAdjunction
import Mathlib.CategoryTheory.Whiskering

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (γP : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (γQ : PairConjugation Q) (hB : AlgebraicPointsSeparate B)
  (hLie : ∀ x, γP.lie x = γQ.lie x)
  (hCoord : ∀ c, r.coordinate (γP.coordinate.equiv c) = γQ.coordinate.equiv (r.coordinate c))

local notation "Res" => restrictCompactFunctor r
local notation "CP" => conjugateFunctor γP hC
local notation "CQ" => conjugateFunctor γQ hB
local notation "DP" => restrictedDualFunctor hC hP
local notation "DQ" => restrictedDualFunctor hB hQ
local notation "HP" => restrictedHermitianDualFunctor γP hC hP
local notation "HQ" => restrictedHermitianDualFunctor γQ hB hQ
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap

/-- For compatible real forms, a comparison for ordinary contragredients gives
the corresponding comparison for Hermitian duals. -/
def hermitianRestrictionComparison
    {R : Representations.{u} P ⥤ Representations.{u} Q}
    (η : DP ⋙ R ≅ (Res).op ⋙ DQ) : HP ⋙ R ≅ (Res).op ⋙ HQ :=
  let χ := conjugateCompactRestrictionIso r γP hC γQ hB hLie hCoord
  let χ' : (CP).op ⋙ (Res).op ≅ (Res).op ⋙ (CQ).op :=
    (Functor.opComp CP Res).symm ≪≫ (NatIso.op χ).symm ≪≫ Functor.opComp Res CQ
  Functor.associator (CP).op DP R ≪≫ Functor.isoWhiskerLeft (CP).op η ≪≫
    (Functor.associator (CP).op (Res).op DQ).symm ≪≫
    Functor.isoWhiskerRight χ' DQ ≪≫ Functor.associator (Res).op (CQ).op DQ

theorem hermitianRestrictionComparison_inv_app
    {R : Representations.{u} P ⥤ Representations.{u} Q}
    (η : DP ⋙ R ≅ (Res).op ⋙ DQ) (X : Representations.{u} P) :
    (hermitianRestrictionComparison r hP hQ γP hC γQ hB hLie hCoord η).inv.app
        (Opposite.op X) =
      (DQ).map ((conjugateCompactRestrictionIso r γP hC γQ hB hLie hCoord).hom.app X).op ≫
        η.inv.app (Opposite.op ((CP).obj X)) := by
  let c := (conjugateCompactRestrictionIso r γP hC γQ hB hLie hCoord).hom.app X
  change ((((𝟙 _ ≫ (DQ).map ((𝟙 _ ≫ c.op) ≫ 𝟙 _)) ≫ 𝟙 _) ≫
    η.inv.app (Opposite.op ((CP).obj X))) ≫ 𝟙 _) =
      (DQ).map c.op ≫ η.inv.app (Opposite.op ((CP).obj X))
  simp only [Category.id_comp, Category.comp_id]

/-- The Hermitian comparison with Zuckerman induction follows from the Bernstein
adjunction and the ordinary contragredient comparison for completed restriction. -/
def hermitianInductionComparison
    {I : Representations.{u} Q ⥤ Representations.{u} P} {R : Representations.{u} P ⥤ Representations.{u} Q}
    (hI : I ⊣ R) (η : DP ⋙ R ≅ (Res).op ⋙ DQ) : I.op ⋙ HP ≅ HQ ⋙ Γ :=
  dualInductionComparison hI (restrictCompactZuckermanAdjunction r hP)
    (restrictedHermitianDualAdjunction γP hC hP) (restrictedHermitianDualAdjunction γQ hB hQ)
    (hermitianRestrictionComparison r hP hQ γP hC γQ hB hLie hCoord η)

end ClassicalFPP.Representations
