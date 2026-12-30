import ClassicalFPP.PairTensor
import ClassicalFPP.RationalTensorMaps
import ClassicalFPP.RegularHomTensor
import ClassicalFPP.PairTensorAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations
set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u
variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] (hA : AlgebraicPointsSeparate A) (X Y Z : Representations.{u} P)

/-- Inverse reassociation of the diagonal algebraic pair actions. -/
def tensorAssocInvIso :
    tensorProduct X (tensorProduct Y Z hA) hA ≅ tensorProduct (tensorProduct X Y hA) Z hA := by
  let e := (TensorProduct.assoc ℂ X.V Y.V Z.V).symm
  refine isoOfLinearEquiv e ⟨?_, ?_⟩
  · intro x v
    have h : e.toLinearMap.comp ((tensorProduct X (tensorProduct Y Z hA) hA).action x) =
        ((tensorProduct (tensorProduct X Y hA) Z hA).action x).comp e.toLinearMap := by
      apply TensorProduct.ext_threefold'
      intro a b c
      simp only [LinearMap.comp_apply,
        tensorProduct_action_tmul X (tensorProduct Y Z hA) hA,
        tensorProduct_action_tmul Y Z hA,
        tensorProduct_action_tmul (tensorProduct X Y hA) Z hA,
        tensorProduct_action_tmul X Y hA, map_add,
        TensorProduct.tmul_add, TensorProduct.add_tmul, e, LinearEquiv.coe_coe,
        TensorProduct.assoc_symm_tmul]
      abel
    exact LinearMap.congr_fun h v
  · let _ := X.coaction
    let _ := Y.coaction
    let _ := Z.coaction
    let _ := tensor ℂ A Y.V Z.V
    let _ := tensor ℂ A X.V Y.V
    let _ := tensor ℂ A X.V (Y.V ⊗[ℂ] Z.V)
    let _ := tensor ℂ A (X.V ⊗[ℂ] Y.V) Z.V
    unfold Representations.coact
    rw [tensorProduct_coaction, tensorProduct_coaction]
    erw [tensorProduct_coaction, tensorProduct_coaction]
    exact (RationalComodule.tensorAssocInv (B := A)
      (X := X.V) (Y := Y.V) (Z := Z.V)).map_coact.symm

@[simp] theorem tensorAssocInvIso_hom_tmul (x : X.V) (y : Y.V) (z : Z.V) :
    linearMap (tensorAssocInvIso hA X Y Z).hom (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) =
      (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z := rfl

/-- Reassociation of the diagonal algebraic pair actions. -/
def tensorAssocIso :
    tensorProduct (tensorProduct X Y hA) Z hA ≅ tensorProduct X (tensorProduct Y Z hA) hA :=
  (tensorAssocInvIso hA X Y Z).symm

@[simp] theorem tensorAssocIso_hom_tmul (x : X.V) (y : Y.V) (z : Z.V) :
    linearMap (tensorAssocIso hA X Y Z).hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) := by
  apply (TensorProduct.assoc ℂ X.V Y.V Z.V).symm.injective
  let e := tensorAssocInvIso hA X Y Z
  let w : (tensorProduct (tensorProduct X Y hA) Z hA).V := (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z
  exact congrArg (fun f : tensorProduct (tensorProduct X Y hA) Z hA ⟶
      tensorProduct (tensorProduct X Y hA) Z hA ↦ linearMap f w) e.inv_hom_id

/-- Interchanging the factors preserves the diagonal algebraic pair actions. -/
def tensorCommIso : tensorProduct X Y hA ≅ tensorProduct Y X hA := by
  let e := TensorProduct.comm ℂ X.V Y.V
  refine isoOfLinearEquiv e ⟨?_, by
    unfold Representations.coact
    rw [tensorProduct_coaction, tensorProduct_coaction]
    exact (tensorComm_colinear X.coaction Y.coaction hA).symm⟩
  intro x v
  have h : e.toLinearMap.comp ((tensorProduct X Y hA).action x) =
      ((tensorProduct Y X hA).action x).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, tensorProduct_action_tmul X Y hA,
      tensorProduct_action_tmul Y X hA, map_add, e,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    exact add_comm _ _
  exact LinearMap.congr_fun h v

@[simp] theorem tensorCommIso_hom_tmul (x : X.V) (y : Y.V) :
    linearMap (tensorCommIso hA X Y).hom (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x := rfl

/-- Reassociation as a natural isomorphism of tensor functors. -/
def tensorRightAssocIso :
    tensorRight Y hA ⋙ tensorRight Z hA ≅ tensorRight (tensorProduct Y Z hA) hA :=
  NatIso.ofComponents (fun U ↦ tensorAssocIso hA U Y Z) (fun {U V} f ↦ by
    apply hom_ext
    apply TensorProduct.ext_threefold
    intro u y z
    change linearMap (tensorAssocIso hA V Y Z).hom ((linearMap f u ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      (linearMap f).rTensor (Y.V ⊗[ℂ] Z.V)
        (linearMap (tensorAssocIso hA U Y Z).hom ((u ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))
    rw [tensorAssocIso_hom_tmul hA V Y Z, tensorAssocIso_hom_tmul hA U Y Z,
      LinearMap.rTensor_tmul])

variable [FiniteDimensional ℂ Y.V] [FiniteDimensional ℂ Z.V]
local instance tensorCoherenceFiniteProduct : FiniteDimensional ℂ (tensorProduct Y Z hA).V :=
  inferInstanceAs (FiniteDimensional ℂ (Y.V ⊗[ℂ] Z.V))

/-- Successive tensor–Hom adjunctions agree with the adjunction for the
tensor product of the two finite-dimensional factors. -/
def tensorDualCompIso :
    tensorRight (finiteDualModule hA Z) hA ⋙ tensorRight (finiteDualModule hA Y) hA ≅
      tensorRight (finiteDualModule hA (tensorProduct Y Z hA)) hA :=
  (((tensorDualAdjunction hA Y).comp (tensorDualAdjunction hA Z)).ofNatIsoLeft
    (tensorRightAssocIso hA Y Z)).rightAdjointUniq
      (tensorDualAdjunction hA (tensorProduct Y Z hA))

/-- Successive transposition is transposition in the tensor product after reassociation. -/
theorem tensorDualCompIso_transpose (V : Representations.{u} P)
    (f : tensorProduct X (tensorProduct Y Z hA) hA ⟶ V) :
    (((tensorDualAdjunction hA Y).comp (tensorDualAdjunction hA Z)).homEquiv X V
        ((tensorRightAssocIso hA Y Z).hom.app X ≫ f)) ≫
        (tensorDualCompIso hA Y Z).hom.app V =
      (tensorDualAdjunction hA (tensorProduct Y Z hA)).homEquiv X V f := by
  let A := ((tensorDualAdjunction hA Y).comp (tensorDualAdjunction hA Z)).ofNatIsoLeft
    (tensorRightAssocIso hA Y Z)
  let B := tensorDualAdjunction hA (tensorProduct Y Z hA)
  have h : A.homEquiv X V f ≫ (A.rightAdjointUniq B).hom.app V = B.homEquiv X V f := by
    rw [A.homEquiv_unit, B.homEquiv_unit, Category.assoc,
      (A.rightAdjointUniq B).hom.naturality, ← Category.assoc,
      Adjunction.unit_rightAdjointUniq_hom_app]
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply] at h
  exact h


end ClassicalFPP.Representations
