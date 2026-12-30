import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.PairCoinvariantAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "Ind" => lieInductionFunctor H P Q hP hi hinc hder
local notation "Res" => restrictLieFunctor H.incl hinc hi

private def restrictLieTrivialIso :
    trivialCoefficientsFunctor.{u} P ⋙ Res ≅ trivialCoefficientsFunctor.{u} Q :=
  NatIso.ofComponents (fun W ↦ by
    refine isoOfLinearEquiv (LinearEquiv.refl ℂ W) ?_
    refine (restrictLieFunctor_intertwines H.incl hinc hi
      (trivialCoefficients P W) (trivialCoefficients Q W) LinearMap.id).mpr ⟨fun _ _ ↦ rfl, ?_⟩
    unfold Representations.coact trivialCoefficients
    rw [coaction_ofCoefficients, coaction_ofCoefficients]
    exact LinearMap.ext fun _ ↦ rfl) (fun _ ↦ hom_ext rfl)

private def inducedCoinvariantAdjunction :
    Ind ⋙ coinvariantFunctor P ⊣ trivialCoefficientsFunctor Q :=
  ((lieInductionAdjunction H P Q hP hi hinc hder).comp (coinvariantAdjunction P)).ofNatIsoRight
    (restrictLieTrivialIso H P Q hi hinc)

/-- Simultaneous coinvariants of an enveloping induced joint module are those of its inducing
coefficient. The comparison is natural in the coefficient. -/
def lieInductionCoinvariantIso : Ind ⋙ coinvariantFunctor P ≅ coinvariantFunctor Q :=
  (inducedCoinvariantAdjunction H P Q hP hi hinc hder).leftAdjointUniq (coinvariantAdjunction Q)

/-- On inducing vectors, the coinvariant comparison is the quotient map of the coefficient. -/
theorem lieInductionCoinvariantIso_generator (Z : Representations.{u} Q) (v : Z.V) :
    ((lieInductionCoinvariantIso H P Q hP hi hinc hder).hom.app Z).hom
      ((coinvariantRelations ((Ind).obj Z)).mkQ (compactLieInducedGenerator H Z.action v)) =
    (coinvariantRelations Z).mkQ v := by
  let a := inducedCoinvariantAdjunction H P Q hP hi hinc hder
  let b := coinvariantAdjunction Q
  have h := Adjunction.unit_leftAdjointUniq_hom_app a b Z
  exact DFunLike.congr_fun (congrArg linearMap h) v

end ClassicalFPP.RationalInduction
