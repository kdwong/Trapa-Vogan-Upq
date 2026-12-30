import ClassicalFPP.RationalCompactGKModule

/-! A rational representation of an algebraic group whose pair Lie algebra
is its full tangent Lie algebra. -/

noncomputable section

open CategoryTheory LieAlgebra LieModule TauCeti.Comodule WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.GKCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates B g)
  (hfull : Function.Bijective P.inclusion)
  (hB : AlgebraicPointsSeparate B)
  (hconj : ∀ (p : WithConv (B →ₐ[ℂ] ℂ))
    (D : AlgebraicGroupLieAlgebra ℂ B),
      atPoint p.ofConv P.adjoint (P.inclusion D) =
        P.inclusion (conjugateTangent p D))

/-- The specified tangent inclusion identifies the pair Lie algebra
with the tangent Lie algebra of the compact group. -/
def fullTangentEquiv : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective P.inclusion hfull

include hconj in
theorem fullTangentEquiv_atPoint
    (p : WithConv (B →ₐ[ℂ] ℂ)) (Y : g) :
    (P.fullTangentEquiv hfull).symm (atPoint p.ofConv P.adjoint Y) =
      conjugateTangent p ((P.fullTangentEquiv hfull).symm Y) := by
  apply hfull.1
  calc
    P.inclusion ((P.fullTangentEquiv hfull).symm
        (atPoint p.ofConv P.adjoint Y)) =
      atPoint p.ofConv P.adjoint Y :=
        (P.fullTangentEquiv hfull).apply_symm_apply _
    _ = atPoint p.ofConv P.adjoint
        (P.inclusion ((P.fullTangentEquiv hfull).symm Y)) :=
          congrArg (atPoint p.ofConv P.adjoint)
            ((P.fullTangentEquiv hfull).apply_symm_apply Y).symm
    _ = P.inclusion
        (conjugateTangent p ((P.fullTangentEquiv hfull).symm Y)) :=
          hconj p _

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ B V)

variable [R : P.Presentation]

/-- The differentiated rational action on the identical vector space
is a representation of the full algebraic pair. -/
def fullTangentRationalModule : Representations.{v} P :=
  RationalComodule.ofTangentEquiv P hB (P.fullTangentEquiv hfull).symm
    (P.fullTangentEquiv hfull).symm_apply_apply (P.fullTangentEquiv_atPoint hfull hconj) c

@[simp] theorem fullTangentRationalModule_coaction :
    (P.fullTangentRationalModule hfull hB hconj c).coaction = c :=
  R.action_injective (Representations.action_coaction _)

end ClassicalFPP.GKCoordinates
