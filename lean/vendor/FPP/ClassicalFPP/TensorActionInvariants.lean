import ClassicalFPP.TopLieChainCycles
import ClassicalFPP.CompactHeckeComodule
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W U E : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- The action on the second tensor factor, with trivial action on the first. -/
abbrev tensorRightAction : W →ₗ[ℂ] Module.End ℂ (V ⊗[ℂ] U) :=
  (LinearMap.lTensorHom V).comp ρ

private abbrev leftComponent (f : V →ₗ[ℂ] ℂ) : V ⊗[ℂ] U →ₗ[ℂ] U :=
  (LinearMap.tensorComponent f).comp (TensorProduct.comm ℂ V U).toLinearMap

private theorem leftComponent_natural (f : V →ₗ[ℂ] ℂ) (F : U →ₗ[ℂ] E)
    (z : V ⊗[ℂ] U) :
    leftComponent V f (F.lTensor V z) = F (leftComponent V f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v u => simp [leftComponent, LinearMap.tensorComponent_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The canonical tensor inclusion has precisely the invariant tensors as its range. -/
theorem tensorActionInvariant_eq_range :
    actionInvariantSubmodule (tensorRightAction ρ V) =
      LinearMap.range ((actionInvariantSubmodule ρ).subtype.lTensor V) := by
  rw [← lTensor_mkQ V (actionInvariantSubmodule ρ)]
  ext z
  constructor
  · intro hz
    apply LinearMap.mem_ker.mpr
    apply (TensorProduct.comm ℂ V (U ⧸ actionInvariantSubmodule ρ)).injective
    apply CompactHecke.tensor_eq_of_components
    intro f
    change leftComponent V f ((actionInvariantSubmodule ρ).mkQ.lTensor V z) =
      leftComponent V f 0
    rw [leftComponent_natural, map_zero]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (mem_actionInvariantSubmodule ρ _).mpr
    intro x
    rw [← leftComponent_natural]
    have hx := (mem_actionInvariantSubmodule (tensorRightAction ρ V) z).mp hz x
    change (ρ x).lTensor V z = 0 at hx
    rw [hx, map_zero]
  · intro hz
    rw [lTensor_mkQ] at hz
    obtain ⟨t, rfl⟩ := hz
    apply (mem_actionInvariantSubmodule (tensorRightAction ρ V) _).mpr
    intro x
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v u =>
      change v ⊗ₜ[ℂ] (ρ x u) = 0
      rw [(mem_actionInvariantSubmodule ρ u).mp u.property x, TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]

/-- Tensoring with a trivial module commutes with taking Lie-invariant vectors. -/
def tensorActionInvariantsEquiv :
    V ⊗[ℂ] actionInvariantSubmodule ρ ≃ₗ[ℂ]
      actionInvariantSubmodule (tensorRightAction ρ V) :=
  (LinearEquiv.ofInjective ((actionInvariantSubmodule ρ).subtype.lTensor V)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := V)
      (actionInvariantSubmodule ρ).subtype Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ (tensorActionInvariant_eq_range ρ V).symm)

@[simp] theorem tensorActionInvariantsEquiv_coe (z : V ⊗[ℂ] actionInvariantSubmodule ρ) :
    (tensorActionInvariantsEquiv ρ V z : V ⊗[ℂ] U) =
      (actionInvariantSubmodule ρ).subtype.lTensor V z := rfl

@[simp] theorem tensorActionInvariantsEquiv_tmul (v : V) (u : actionInvariantSubmodule ρ) :
    (tensorActionInvariantsEquiv ρ V (v ⊗ₜ[ℂ] u) : V ⊗[ℂ] U) = v ⊗ₜ[ℂ] (u : U) := rfl

end ClassicalFPP.LieCochain
