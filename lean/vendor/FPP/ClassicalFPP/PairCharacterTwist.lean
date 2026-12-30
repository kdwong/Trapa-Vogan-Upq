import SharedGK.CharacterTwists.TwistEquations
import ClassicalFPP.AlgebraicCohomology

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
universe v

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (Z : Representations.{v} P) (c : GroupLike ℂ B)
  (a : g →ₗ⁅ℂ⁆ Module.End ℂ Z.V) (t : g →ₗ[ℂ] ℂ)
  (ha : ∀ x v, a x v = Z.action x v + t x • v)
  (ht : ∀ x, t.rTensor B (P.adjoint.coact x) = t x ⊗ₜ[ℂ] (1 : B))

/-- A group-like character twists an algebraic joint module and adds its
differential to the infinitesimal action. -/
def twistCharacter (hd : ∀ D, t (P.inclusion D) = tangentFunctional B D (c : B)) : Representations.{v} P :=
  Representations.ofCoefficients (Z.V) (a)
    (letI := Z.coaction; RationalComodule.twist c) <| (GKCoordinates.compatible_iff _ _ _).mpr
    (GKCoordinates.twist_equations Z.action Z.coaction ((P.compatible_iff _ _).mp Z.compatible)
      c a t ha ht hd)

end ClassicalFPP.Representations
