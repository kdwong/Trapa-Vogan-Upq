import SharedGK.Modules.Basic
import SharedGK.Comparison.CanonicalTwist
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Lie restriction and the canonical isomorphisms of its adjoints. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

open Representations

local notation "p" => parabolicStable Q hb
local notation "q" => oppositeStable Q hb

/-- Both restrictions on the same modules have identical underlying linear maps. -/
def lieRestrictionIso {A g : Type} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {U : LieSubalgebra ℂ g}
    {G : GKCoordinates A g} [R : G.Presentation] (S : GKCoordinates A U)
    (hi : U.incl.comp S.inclusion = G.inclusion)
    (hc : (U.incl.toLinearMap.rTensor A).comp S.adjoint.coact =
      G.adjoint.coact.comp U.incl.toLinearMap) :
    letI := R.subalgebra S hi hc
    restrictLieFunctor U.incl hi hc ≅ (R.stable S hi hc).restrict := by
  letI := R.subalgebra S hi hc
  exact NatIso.ofComponents (fun X ↦ by
    refine GK.isoOfLinearEquiv (LinearEquiv.refl ℂ X.V) ?_ (fun _ _ ↦ rfl)
    intro k v
    exact LinearMap.congr_fun (DFunLike.congr_fun
      (Representations.action_coaction (P := G) X) k) v) (fun _ ↦ GK.hom_ext rfl)

/-- The isomorphism of right adjoints induced by the identity on restriction. -/
def coinductionIdentity :
    letI := restrictedPresentation Q hb
    Q.lieCoinductionFunctor ≅ (p).coinduce := by
  letI := restrictedPresentation Q hb
  let a := RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion
  let e := lieRestrictionIso (G := Q.ambientPair) Q.parabolicPair Q.parabolic_inclusion
    Q.parabolic_adjoint
  exact Adjunction.rightAdjointUniq (a.ofNatIsoLeft e) (p).coinductionAdjunction

/-- The isomorphism of left adjoints for the opposite parabolic. -/
def inductionIdentity :
    letI := restrictedPresentation Q hb
    Q.oppositeInductionFunctor ≅ (q).induce := by
  letI := restrictedPresentation Q hb
  let a := RationalInduction.lieInductionAdjunction Q.oppositeParabolic Q.ambientPair Q.oppositePair
    Q.ambient_preservesBracket Q.oppositePair_adjoint Q.opposite_inclusion
    Q.ambient_adjoint_differential
  let e := lieRestrictionIso (G := Q.ambientPair) Q.oppositePair Q.opposite_inclusion
    Q.oppositePair_adjoint
  exact Adjunction.leftAdjointUniq (a.ofNatIsoRight e) (q).inductionAdjunction

def normalizedCoinductionIdentity :
    letI := restrictedPresentation Q hb
    Q.normalizedCoinductionFunctor ≅ (positiveProjection Q hb).normalizedCoinduction := by
  letI := restrictedPresentation Q hb
  exact (Functor.associator Q.determinantFunctor Q.parabolicInflationFunctor
      Q.lieCoinductionFunctor).symm ≪≫
    Functor.isoWhiskerLeft _ (coinductionIdentity Q hb) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _ (inflationIdentity Q hb) ≪≫
        Functor.isoWhiskerRight (determinantIdentity Q hb) _) _

def normalizedInductionIdentity :
    letI := restrictedPresentation Q hb
    Q.normalizedInductionFunctor ≅ (opposed Q hb).normalizedInduction := by
  letI := restrictedPresentation Q hb
  exact (Functor.associator Q.determinantFunctor Q.oppositeInflationFunctor
      Q.oppositeInductionFunctor).symm ≪≫
    Functor.isoWhiskerLeft _ (inductionIdentity Q hb) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft _ (oppositeInflationIdentity Q hb) ≪≫
        Functor.isoWhiskerRight (determinantIdentity Q hb) _) _

end ClassicalFPP.ABPTV
