import ClassicalFPP.PairTensor
import ClassicalFPP.RationalTensorMaps

/-! The diagonal tensor actions of algebraic pairs via rational
equivariance. -/

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]

private def swapComodule {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ A V] [TauCeti.Comodule ℂ A W] :
    letI := tensor ℂ A V W
    letI := tensor ℂ A W V
    Hom ℂ A (V ⊗[ℂ] W) (W ⊗[ℂ] V) := by
  let _ := tensor ℂ A V W
  let _ := tensor ℂ A W V
  refine ⟨(TensorProduct.comm ℂ V W).toLinearMap, ?_⟩
  apply TensorProduct.ext'
  intro v w
  change (TensorProduct.comm ℂ V W).toLinearMap.rTensor A
    ((tensor ℂ A V W).coact (v ⊗ₜ[ℂ] w)) =
      (tensor ℂ A W V).coact (w ⊗ₜ[ℂ] v)
  rw [tensor_coact, tensorCoact_tmul, tensor_coact, tensorCoact_tmul]
  exact tensorCombine_comm (TauCeti.Comodule.coact (R := ℂ) (C := A) v)
    (TauCeti.Comodule.coact (R := ℂ) (C := A) w)

variable (X Y : Representations.{u} P)

private def rationalTensorAction : g →ₗ⁅ℂ⁆ Module.End ℂ (X.V ⊗[ℂ] Y.V) :=
  letI := LieRingModule.compLieHom X.V X.action
  letI := LieModule.compLieHom X.V X.action
  letI := LieRingModule.compLieHom Y.V Y.action
  letI := LieModule.compLieHom Y.V Y.action
  LieModule.toEnd ℂ g (X.V ⊗[ℂ] Y.V)

private theorem rationalTensorAction_tmul (x : g) (v : X.V) (w : Y.V) :
    rationalTensorAction X Y x (v ⊗ₜ[ℂ] w) =
      X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action x w := rfl

include X Y in
/-- The tensor product of joint modules with diagonal Lie action and
the tensor product of their rational compact coactions. -/
@[instance_reducible] def rationalTensorProduct : Representations.{u} P := by
  let _ := X.coaction
  let _ := Y.coaction
  let _ := tensor ℂ A X.V Y.V
  refine Representations.ofCoaction (ModuleCat.of ℂ (X.V ⊗[ℂ] Y.V)) (rationalTensorAction X Y)
    (tensor ℂ A X.V Y.V) ?_ ?_
  · intro D
    apply TensorProduct.ext'
    intro v w
    rw [rationalTensorAction_tmul, differential_tensor D, X.differential, Y.differential]
  · let _ := P.adjoint
    let _ := tensor ℂ A Y.V X.V
    let _ := tensor ℂ A g X.V
    let _ := tensor ℂ A g Y.V
    let _ := tensor ℂ A g (X.V ⊗[ℂ] Y.V)
    let _ := tensor ℂ A g (Y.V ⊗[ℂ] X.V)
    let _ := tensor ℂ A (g ⊗[ℂ] X.V) Y.V
    let _ := tensor ℂ A (g ⊗[ℂ] Y.V) X.V
    obtain ⟨a, ha⟩ := X.covariance
    obtain ⟨b, hb⟩ := Y.covariance
    let F := (Hom.tensorMap a (Hom.id ℂ A Y.V)).comp
      (tensorAssocInv (B := A) (X := g) (Y := X.V) (Z := Y.V))
    let G := (swapComodule (A := A) (V := Y.V) (W := X.V)).comp
      (((Hom.tensorMap b (Hom.id ℂ A X.V)).comp
        (tensorAssocInv (B := A) (X := g) (Y := Y.V) (Z := X.V))).comp
          (Hom.tensorMap (Hom.id ℂ A g) (swapComodule (A := A) (V := X.V) (W := Y.V))))
    refine ⟨F + G, ?_⟩
    apply TensorProduct.ext_threefold'
    intro x v w
    change a.toLinearMap (x ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w +
        v ⊗ₜ[ℂ] b.toLinearMap (x ⊗ₜ[ℂ] w) = _
    rw [ha, hb]
    rfl

/-- The rational coefficients of the tensor product are the tensor
coefficients of the two given actions. -/
theorem rationalTensorProduct_coaction :
    letI := X.coaction
    letI := Y.coaction
    (rationalTensorProduct X Y).coaction = tensor ℂ A X.V Y.V := by
  letI := X.coaction
  letI := Y.coaction
  exact R.action_injective (action_coaction (rationalTensorProduct X Y))

@[simp] theorem rationalTensorProduct_action_tmul (x : g) (v : X.V) (w : Y.V) :
    (rationalTensorProduct X Y).action x (v ⊗ₜ[ℂ] w) =
      X.action x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.action x w :=
  rationalTensorAction_tmul X Y x v w

end ClassicalFPP.Representations
