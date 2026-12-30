import ClassicalFPP.PairComplex
import Mathlib.CategoryTheory.Abelian.Exact
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalTangent
import Mathlib.Algebra.Lie.TensorProduct

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] (X Y : Representations.{u} P)

private def tensorAction : g →ₗ⁅ℂ⁆ Module.End ℂ (X.V ⊗[ℂ] Y.V) :=
  letI := LieRingModule.compLieHom X.V X.action
  letI := LieModule.compLieHom X.V X.action
  letI := LieRingModule.compLieHom Y.V Y.action
  letI := LieModule.compLieHom Y.V Y.action
  LieModule.toEnd ℂ g (X.V ⊗[ℂ] Y.V)

private theorem tensorAction_tmul (x : g) (v : X.V) (w : Y.V) :
    tensorAction X Y x (v ⊗ₜ[ℂ] w) = X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action x w := by
  let _ := LieRingModule.compLieHom X.V X.action
  let _ := LieModule.compLieHom X.V X.action
  let _ := LieRingModule.compLieHom Y.V Y.action
  let _ := LieModule.compLieHom Y.V Y.action
  exact TensorProduct.LieModule.lie_tmul_right x v w

theorem atPoint_action (p : A →ₐ[ℂ] ℂ) (x : g) (v : X.V) :
    atPoint p X.coaction (X.action x v) =
      X.action (atPoint p P.adjoint x) (atPoint p X.coaction v) := by
  let _ := X.coaction
  let _ := P.adjoint
  let _ := tensor ℂ A g X.V
  obtain ⟨f, hf⟩ := X.covariance
  have e := atPoint_natural p f.toLinearMap f.map_coact (x ⊗ₜ[ℂ] v)
  rw [atPoint_tensor p P.adjoint X.coaction] at e
  simpa only [hf, TensorProduct.lift.tmul, LieHom.coe_toLinearMap] using e

variable (hA : AlgebraicPointsSeparate A)

local notation "CX" => X.coaction
local notation "CY" => Y.coaction
local notation "CT" => tensor ℂ A X.V Y.V

/-- The tensor product of two algebraic joint modules, with the diagonal actions. -/
abbrev tensorProduct : Representations.{u} P :=
  letI := CX
  letI := CY
  ofCoefficients (ModuleCat.of ℂ (X.V ⊗[ℂ] Y.V)) (tensorAction X Y) CT <| by
      refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
      · intro D
        apply TensorProduct.ext'
        intro v w
        rw [tensorAction_tmul, differential_tensor D, X.differential, Y.differential]
      · let _ := CT
        let _ := P.adjoint
        let _ := tensor ℂ A g (X.V ⊗[ℂ] Y.V)
        let F := TensorProduct.lift (tensorAction X Y).toLinearMap
        refine ⟨⟨F, ?_⟩, rfl⟩
        apply colinear_of_algebraicPoints hA
        intro p z
        have hz : F.comp (atPoint p (tensor ℂ A g (X.V ⊗[ℂ] Y.V))) = (atPoint p CT).comp F := by
          apply TensorProduct.ext'
          intro x t
          have ht :
              (tensorAction X Y (atPoint p P.adjoint x)).comp (atPoint p CT) =
                (atPoint p CT).comp (tensorAction X Y x) := by
            apply TensorProduct.ext'
            intro v w
            simp only [LinearMap.comp_apply, atPoint_tensor p CX CY, tensorAction_tmul, map_add,
              atPoint_action]
          simpa only [LinearMap.comp_apply, atPoint_tensor p P.adjoint CT,
            F, TensorProduct.lift.tmul, LieHom.coe_toLinearMap] using LinearMap.congr_fun ht t
        exact LinearMap.congr_fun hz z

theorem tensorProduct_coaction :
    letI := CX
    letI := CY
    (tensorProduct X Y hA).coaction = CT := by
  letI := CX
  letI := CY
  exact R.action_injective (action_coaction (tensorProduct X Y hA))

@[simp] theorem tensorProduct_action_tmul (x : g) (v : X.V) (w : Y.V) :
    (tensorProduct X Y hA).action x (v ⊗ₜ[ℂ] w) =
      X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action x w :=
  tensorAction_tmul X Y x v w

/-- Tensoring on the right with a fixed joint module is functorial. -/
abbrev tensorRight : Representations.{u} P ⥤ Representations.{u} P where
  obj X := tensorProduct X Y hA
  map {X X'} f := ofMap ((linearMap f).rTensor Y.V) (by
    refine ⟨fun x z ↦ ?_, ?_⟩
    · have h : ((linearMap f).rTensor Y.V).comp (tensorAction X Y x) =
          (tensorAction X' Y x).comp ((linearMap f).rTensor Y.V) := by
        apply TensorProduct.ext'
        intro v w
        have hv : linearMap f (X.action x v) = X'.action x (linearMap f v) :=
          (morphism_intertwines f).1 x v
        simp only [LinearMap.comp_apply, tensorAction_tmul, map_add, LinearMap.rTensor_tmul, hv]
      exact LinearMap.congr_fun h z
    · let _ := X.coaction
      let _ := X'.coaction
      let _ := Y.coaction
      let _ := tensor ℂ A X.V Y.V
      let _ := tensor ℂ A X'.V Y.V
      let h : Hom ℂ A X.V X'.V := ⟨linearMap f, (morphism_intertwines f).2.symm⟩
      unfold Representations.coact
      rw [tensorProduct_coaction, tensorProduct_coaction]
      exact (Hom.tensorMap h (Hom.id ℂ A Y.V)).map_coact.symm)
  map_id X := hom_ext (by
    apply TensorProduct.ext'
    intro v w
    rfl)
  map_comp f g := hom_ext (by
    apply TensorProduct.ext'
    intro v w
    change ((linearMap (f ≫ g)).rTensor Y.V) (v ⊗ₜ[ℂ] w) =
      ((linearMap g).rTensor Y.V) (((linearMap f).rTensor Y.V) (v ⊗ₜ[ℂ] w))
    simp only [linearMap_comp, LinearMap.comp_apply, LinearMap.rTensor_tmul])

instance : (tensorRight Y hA).Additive where
  map_add := by
    intro X Z f g
    apply hom_ext
    apply TensorProduct.ext'
    intro v w
    change ((linearMap (f + g)).rTensor Y.V) (v ⊗ₜ[ℂ] w) =
      ((linearMap f).rTensor Y.V) (v ⊗ₜ[ℂ] w) + ((linearMap g).rTensor Y.V) (v ⊗ₜ[ℂ] w)
    simp only [linearMap_add, LinearMap.rTensor_tmul, LinearMap.add_apply, TensorProduct.add_tmul]

instance instPreservesHomologyTensorRight : (tensorRight Y hA).PreservesHomology :=
  Functor.preservesHomology_of_map_exact (tensorRight Y hA) (by
    intro S h
    apply shortComplex_exact_of_range
    have he := LinearMap.exact_iff.mpr ((shortComplex_exact_iff_range S).mp h).symm
    exact (Module.Flat.rTensor_exact (M := Y.V) he).linearMap_ker_eq.symm)

instance : (tensorRight Y hA).PreservesMonomorphisms where
  preserves f _ :=
    mono_of_injective _ (Module.Flat.rTensor_preserves_injective_linearMap (linearMap f) (injective_of_mono f))

end ClassicalFPP.Representations
