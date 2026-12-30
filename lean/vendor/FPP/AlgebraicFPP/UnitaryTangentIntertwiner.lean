import AlgebraicFPP.CompactTangentObject
import AlgebraicFPP.UnitaryCompactConnected
import AlgebraicFPP.UnitaryFactorsAction
import ClassicalFPP.RationalConnectedIntertwiners

/-! Compact intertwiners from the two differential actions. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4150
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open RationalComodule Representations UnitarySection UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
local notation "k" => AlgebraicGroupLieAlgebra ℂ (B₀)
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)

include C in
/-- A linear map between the compact tangent modules is rational as
soon as it intertwines every compact differential. -/
theorem lift_compact_tangent {T S : Representations.{0} K}
    (f : T.V →ₗ[ℂ] S.V)
    (hf : ∀ D x, f (T.action ((K).inclusion D) x) = S.action ((K).inclusion D) (f x)) :
    ∃ b : T ⟶ S, linearMap b = f := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (k) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := T.coaction
  letI := S.coaction
  let h : Hom ℂ (B₀) T.V S.V :=
    ⟨f,colinear_of_lieIntertwining_of_connected R.separates
      (CompactFactor.unitary_connected C.compact R.separates) f (by
        intro D x
        exact (congrArg f (LinearMap.congr_fun (T.differential D) x).symm).trans
          ((hf D x).trans (LinearMap.congr_fun (S.differential D) (f x))))⟩
  exact ⟨(fullCompactHomEquiv P.inclusion.surjective_rangeRestrict T S).symm h,rfl⟩

theorem tangentObject_action (τ : CompactType A) (D : k) (x : Vᶜ τ) :
    (τ.tangentObject P).action ((K).inclusion D) x = typeLie τ D x := by
  have h := LinearMap.congr_fun ((τ.tangentObject P).differential D) x
  change _ = LinearMap.tensorComponent (tangentFunctional (B₀) D)
    ((τ.tangentObject P).coaction.coact x) at h
  rw [τ.tangentObject_coaction P] at h
  exact h

theorem tangent_tensor_action (τ : CompactType A) (X : Representations.{0} P)
    (D : k) (v : (Vᶜ τ) ⊗[ℂ] X.V) :
    (tensorProduct (τ.tangentObject P) ((Res).obj X) R.separates).action
      ((K).inclusion D) v =
        BilinearCoefficient.tensorAction (typeLie τ D) (X.action (P.inclusion D)) v := by
  induction v using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul x y =>
    rw [tensorProduct_action_tmul,BilinearCoefficient.tensorAction_tmul,tangentObject_action]
    rfl

end UnitaryMatrixCoordinates

end ClassicalFPP
