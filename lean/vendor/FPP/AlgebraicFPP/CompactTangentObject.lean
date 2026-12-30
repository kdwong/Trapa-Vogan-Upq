import AlgebraicFPP.InductionStageRestriction
import AlgebraicFPP.CompactMutualGeneration

/-! Rational compact types on the full compact tangent pair. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule
namespace CompactType

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [R : P.Presentation]
local notation "C" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor

private theorem tangent_full : Function.Bijective (K).inclusion :=
  ⟨fun _ _ h ↦ R.injective (congrArg Subtype.val h),P.inclusion.surjective_rangeRestrict⟩

/-- The compact type with its differentiated action of the compact
tangent image. Its underlying space is unchanged. -/
abbrev tangentObject (τ : CompactType A) : Representations.{0} K :=
  (K).fullTangentRationalModule (tangent_full P) R.separates
    (P.tangentImagePresentation R.separates R.conjugate_inclusion).conjugate_inclusion τ.action

@[simp] theorem tangentObject_coaction (τ : CompactType A) :
    (τ.tangentObject P).coaction = τ.action :=
  (K).fullTangentRationalModule_coaction (tangent_full P) R.separates
    (P.tangentImagePresentation R.separates R.conjugate_inclusion).conjugate_inclusion τ.action

instance tangentObject_finite (τ : CompactType A) :
    FiniteDimensional ℂ (τ.tangentObject P).V :=
  inferInstanceAs (FiniteDimensional ℂ (Fin τ.dim → ℂ))

/-- Compact multiplicities as morphisms for the full compact tangent
pair, with the same linear map on vectors. -/
def tangentHom (τ : CompactType A) (Y : Representations.{0} P) :
    letI := τ.action
    letI := Y.coaction
    (τ.tangentObject P ⟶ (Res).obj Y) ≃ₗ[ℂ] Hom ℂ (C) (Fin τ.dim → ℂ) Y.V := by
  let T := τ.tangentObject P
  let W := (Res).obj Y
  have h : W.coaction = Y.coaction :=
    inflate_coaction P.tangentImage.incl
      (P.tangentImagePair_inclusion R.separates R.conjugate_inclusion)
      (P.tangentImagePair_adjoint R.separates R.conjugate_inclusion) Y
  letI := T.coaction
  letI := W.coaction
  exact (fullCompactHomEquiv P.inclusion.surjective_rangeRestrict T W).trans
    (homAlongCoaction (U := Fin τ.dim → ℂ) (V := Y.V) (τ.tangentObject_coaction P) h)

theorem tangentHom_linear (τ : CompactType A) (Y : Representations.{0} P)
    (f : τ.tangentObject P ⟶ (Res).obj Y) :
    letI := τ.action
    letI := Y.coaction
    (τ.tangentHom P Y f).toLinearMap = linearMap f := rfl

theorem tangentHom_comp (τ : CompactType A) {N X : Representations.{0} P}
    (f : τ.tangentObject P ⟶ (Res).obj N) (q : N ⟶ X) :
    linearMap (f ≫ (Res).map q) = (linearMap q).comp
      (linearMap (X := τ.tangentObject P) (Y := (Res).obj N) f) := rfl

end CompactType

end ClassicalFPP
