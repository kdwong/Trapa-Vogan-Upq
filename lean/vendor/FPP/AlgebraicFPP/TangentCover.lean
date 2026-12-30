import ClassicalFPP.SectionSevenPairCover
import ClassicalFPP.HopfCotangentInjection

/-! Differentials of morphisms of connected compact groups.
A covering compatible with faithful infinitesimal inclusions has a
canonical inverse differential. -/

noncomputable section
open Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 2620
set_option quotPrecheck false

namespace ClassicalFPP

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

/-- The inverse morphism induces the inverse tangent map. -/
theorem coordinateTangentMap_inverse (E : A ≃ₐc[ℂ] B) (Y : AlgebraicGroupLieAlgebra ℂ A) :
    coordinateTangentMap E.toBialgHom (coordinateTangentMap E.symm.toBialgHom Y) = Y := by
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional]
  apply LinearMap.ext
  intro a
  exact (LinearMap.congr_fun (coordinateTangentMap_functional E.symm.toBialgHom Y) (E a)).trans
    (congrArg (tangentFunctional A Y) (E.symm_apply_apply a))

/-- The differential of a dominant morphism of connected
affine algebraic groups over the complex numbers is surjective. -/
theorem coordinateTangentMap_surjective (φ : A →ₐc[ℂ] B) (hinj : Function.Injective φ)
    (hA : AlgebraicPointsSeparate A) (ha : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hB : AlgebraicPointsSeparate B) (hb : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    Function.Surjective (coordinateTangentMap φ) := by
  let : IsDomain A := isDomain_of_connected_algebraicPointsSeparate hA ha
  let : IsDomain B := isDomain_of_connected_algebraicPointsSeparate hB hb
  intro Y
  obtain ⟨Z,hZ⟩ := hopfTangentRestriction_surjective φ hinj Y
  refine ⟨Z,?_⟩
  rw [← hZ]
  apply tangentFunctional_injective
  rw [coordinateTangentMap_functional]
  exact LinearMap.ext fun a ↦ (hopfTangentRestriction_apply φ Z a).symm

namespace SectionSeven.PairCover

variable {g h : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} {P' : GKCoordinates B h}
  {Γ : PairConjugation P} {Γ' : PairConjugation P'}
  (F : PairCover Γ Γ')

theorem tangent_bijective (hA : AlgebraicPointsSeparate A)
    (ha : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hb : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hi : Function.Injective P'.inclusion) :
    Function.Bijective (coordinateTangentMap F.coordinates) := by
  refine ⟨?_, coordinateTangentMap_surjective F.coordinates F.injective hA ha F.points hb⟩
  intro Y Z he
  apply hi
  apply F.lie.injective
  exact (F.inclusion Y).trans ((congrArg P.inclusion he).trans (F.inclusion Z).symm)

end SectionSeven.PairCover
end ClassicalFPP
