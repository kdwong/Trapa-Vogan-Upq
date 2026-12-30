import ClassicalFPP.RationalInductionLift

noncomputable section

open TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [R : P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g

local notation "Ind" => pairModule H P Q Z hP hi hinc hder

/-- The quotient defining Lie induction commutes with the compact action
when the coefficient coaction is written in any equal form. -/
theorem projection_colinear_of_coaction (c : TauCeti.Comodule ℂ B Z.V) (e : Z.coaction = c) :
    letI := EnvelopingCoaction.comodule P.adjoint hP
    letI := c
    let q : U ⊗[ℂ] Z.V →ₗ[ℂ] (Ind).V := (compactLieInductionRelations H Z.action).mkQ.restrictScalars ℂ
    q.rTensor B ∘ₗ (tensor ℂ B U Z.V).coact = (Ind).coact.comp q := by
  subst c
  letI := EnvelopingCoaction.comodule P.adjoint hP
  letI := Z.coaction
  letI := tensor ℂ B U Z.V
  letI := pairCoaction H P Q Z hP hi
  let q := quotientHom H Z.action P.adjoint hP Q.adjoint Z.coaction hi (inducing_covariance H Q Z)
  unfold Representations.coact
  rw [pairModule_coaction]
  exact q.map_coact


end ClassicalFPP.RationalInduction
