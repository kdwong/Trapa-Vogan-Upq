import ClassicalFPP.LieInductionCoinvariants
import ClassicalFPP.LieInductionExact
import ClassicalFPP.LeftDerivedProjection
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Adjunction.Additive

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)

local notation "Ind" => lieInductionFunctor H P Q hP hi hinc hder
local notation "C₀" => coinvariantFunctor Q
local notation "C₁" => coinvariantFunctor P

instance lieInductionFunctor_additive : (Ind).Additive :=
  (lieInductionAdjunction H P Q hP hi hinc hder).left_adjoint_additive

/-- Enveloping induction at fixed compact group is exact. -/
theorem lieInduction_preservesHomology : (Ind).PreservesHomology := by
  let _ : (Ind).IsLeftAdjoint := (lieInductionAdjunction H P Q hP hi hinc hder).isLeftAdjoint
  let _ := lieInduction_preservesMonomorphisms H P Q hP hi hinc hder
  exact (Ind).preservesHomology_of_preservesMonos_and_cokernels

/-- Enveloping induction at fixed compact group preserves projective objects. -/
theorem lieInduction_preservesProjectiveObjects : (Ind).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (lieInductionAdjunction H P Q hP hi hinc hder)

local instance : (Ind).PreservesHomology :=
  lieInduction_preservesHomology H P Q hP hi hinc hder

local instance : (Ind).PreservesProjectiveObjects :=
  lieInduction_preservesProjectiveObjects H P Q hP hi hinc hder

private def coinvariantShapiroComparison :
    (C₀) ⋙ 𝟭 (ModuleCat.{u} ℂ) ≅ (Ind) ⋙ (C₁) :=
  Functor.rightUnitor (C₀) ≪≫ (lieInductionCoinvariantIso H P Q hP hi hinc hder).symm

variable [EnoughProjectives (Representations.{u} Q)] [EnoughProjectives (Representations.{u} P)]

set_option maxHeartbeats 400000 in
/-- The relative Shapiro comparison for simultaneous Lie and compact coinvariants.
It is natural in the inducing coefficient and holds in every degree. -/
def lieInductionDerivedCoinvariantIso (n : ℕ) :
    (C₀).leftDerived n ≅ (Ind) ⋙ (C₁).leftDerived n :=
  (Functor.rightUnitor ((C₀).leftDerived n)).symm ≪≫
    LeftDerived.projectionIso (C₀) (𝟭 (ModuleCat.{u} ℂ)) (Ind)
      (coinvariantShapiroComparison H P Q hP hi hinc hder) n

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Shapiro comparison is computed by applying the ordinary coinvariant
comparison to any projective resolution of the inducing coefficient. -/
theorem lieInductionDerivedCoinvariantIso_hom_app_resolution
    (Z : Representations.{u} Q) (J : ProjectiveResolution Z) (n : ℕ) :
    (lieInductionDerivedCoinvariantIso H P Q hP hi hinc hder n).hom.app Z =
      (LeftDerived.projectionIsoObj (C₀) (𝟭 (ModuleCat.{u} ℂ)) (Ind)
        (coinvariantShapiroComparison H P Q hP hi hinc hder) n J).hom := by
  simpa only [lieInductionDerivedCoinvariantIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.rightUnitor_inv_app, Category.id_comp] using
    LeftDerived.projectionIso_hom_app_eq (C₀) (𝟭 (ModuleCat.{u} ℂ)) (Ind)
      (coinvariantShapiroComparison H P Q hP hi hinc hder) n J

end ClassicalFPP.RationalInduction
