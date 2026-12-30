import ClassicalFPP.PairKernels
import ClassicalFPP.RationalComoduleProduct
import Mathlib.Algebra.Module.PUnit
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import TauCeti.Algebra.Coalgebra.Comodule.Trivial

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] (X Y : Representations.{u} P)

private def productAction : g →ₗ⁅ℂ⁆ Module.End ℂ (X.V × Y.V) where
  toFun a := (X.action a).prodMap (Y.action a)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun (map_add X.action a b) x.1)
      (LinearMap.congr_fun (map_add Y.action a b) x.2)
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun (map_smul X.action c a) x.1)
      (LinearMap.congr_fun (map_smul Y.action c a) x.2)
  map_lie' {a b} := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun (X.action.map_lie a b) x.1)
      (LinearMap.congr_fun (Y.action.map_lie a b) x.2)

local notation "ρprod" => RationalComodule.product X.coaction Y.coaction
local notation "ι₁" => RationalComodule.productFst X.coaction Y.coaction
local notation "ι₂" => RationalComodule.productSnd X.coaction Y.coaction

/-- The direct product of two representations of the same pair. -/
def productPair : Representations.{u} P :=
  Representations.ofCoefficients (ModuleCat.of ℂ (X.V × Y.V)) (productAction X Y)
    (ρprod) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · let _ := X.coaction
      let _ := Y.coaction
      let _ := ρprod
      intro D
      apply LinearMap.ext
      intro v
      apply Prod.ext
      · change X.action (P.inclusion D) v.1 = _
        rw [X.differential]
        exact RationalComodule.differential_natural D ι₁ v
      · change Y.action (P.inclusion D) v.2 = _
        rw [Y.differential]
        exact RationalComodule.differential_natural D ι₂ v
    · let _ := P.adjoint
      let _ := X.coaction
      let _ := Y.coaction
      let _ := ρprod
      let _ := TauCeti.Comodule.tensor ℂ A g X.V
      let _ := TauCeti.Comodule.tensor ℂ A g Y.V
      let _ := TauCeti.Comodule.tensor ℂ A g (X.V × Y.V)
      obtain ⟨f, hf⟩ := X.covariance
      obtain ⟨h, hh⟩ := Y.covariance
      let i := TauCeti.Comodule.Hom.id ℂ A g
      refine ⟨RationalComodule.productLift X.coaction Y.coaction
        (f.comp (TauCeti.Comodule.Hom.tensorMap i ι₁))
        (h.comp (TauCeti.Comodule.Hom.tensorMap i ι₂)), ?_⟩
      apply TensorProduct.ext'
      intro a v
      change (f.toLinearMap (a ⊗ₜ[ℂ] v.1), h.toLinearMap (a ⊗ₜ[ℂ] v.2)) = productAction X Y a v
      rw [hf, hh]
      rfl

theorem productPair_coaction : (productPair X Y).coaction = ρprod :=
  R.action_injective (action_coaction (productPair X Y))

abbrev productFst : productPair X Y ⟶ X := by
  let _ := X.coaction
  let _ := ρprod
  refine ofMap (ι₁).toLinearMap ⟨fun _ _ ↦ rfl, ?_⟩
  unfold coact
  rw [productPair_coaction]
  exact (ι₁).map_coact.symm

abbrev productSnd : productPair X Y ⟶ Y := by
  let _ := Y.coaction
  let _ := ρprod
  refine ofMap (ι₂).toLinearMap ⟨fun _ _ ↦ rfl, ?_⟩
  unfold coact
  rw [productPair_coaction]
  exact (ι₂).map_coact.symm

def productLift {W : Representations.{u} P} (f : W ⟶ X) (h : W ⟶ Y) : W ⟶ productPair X Y := by
  let _ := W.coaction
  let _ := X.coaction
  let _ := Y.coaction
  let _ := ρprod
  let F := RationalComodule.productLift X.coaction Y.coaction
    (toComoduleHom (morphism_intertwines f)) (toComoduleHom (morphism_intertwines h))
  refine ofMap F.toLinearMap ⟨fun a v ↦ ?_, ?_⟩
  · exact Prod.ext ((morphism_intertwines f).1 a v) ((morphism_intertwines h).1 a v)
  · unfold coact
    rw [productPair_coaction]
    exact F.map_coact.symm

end ClassicalFPP.Representations
