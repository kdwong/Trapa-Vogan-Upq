import SharedGK.Modules.Basic
import ClassicalFPP.ClassicalGroup
import ClassicalFPP.CompactHeckeAction

noncomputable section

open WithConv Langlands.LinearAlgebraicGroups
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP

variable {B : Type*} [CommRing B] [Bialgebra ℂ B]

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem invariant_component (D : AlgebraicGroupLieAlgebra ℂ B) (b : B) :
    LinearMap.tensorComponent (tangentFunctional B D) (Coalgebra.comul b) = D.val b := by
  exact congrArg (fun E : Derivation ℂ B B ↦ E b)
    (extend_evaluateDerivationAtIdentity ℂ B D.val D.property)

/-- Convolution of tangent functionals is composition of invariant derivations at the identity. -/
theorem tangent_convolution_mul (D E : AlgebraicGroupLieAlgebra ℂ B) (b : B) :
    (toConv (tangentFunctional B D) * toConv (tangentFunctional B E)).ofConv b =
      tangentFunctional B D (E.val b) := by
  have h : (LinearMap.mul' ℂ ℂ).comp
      (TensorProduct.map (tangentFunctional B D) (tangentFunctional B E)) =
      (tangentFunctional B D).comp (LinearMap.tensorComponent (tangentFunctional B E)) := by
    apply TensorProduct.ext'
    intro x y
    simp [mul_comm]
  change ((LinearMap.mul' ℂ ℂ).comp
    (TensorProduct.map (tangentFunctional B D) (tangentFunctional B E))) (Coalgebra.comul b) = _
  rw [h, LinearMap.comp_apply, invariant_component]

/-- The Lie algebra of the affine group acts through its tangent convolution functionals. -/
def tangentConvolution : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ WithConv (B →ₗ[ℂ] ℂ) where
  toFun D := toConv (tangentFunctional B D)
  map_add' D E := by
    apply WithConv.ext
    ext b
    exact map_add Coalgebra.counit (D.val b) (E.val b)
  map_smul' z D := by
    apply WithConv.ext
    ext b
    exact map_smul Coalgebra.counit z (D.val b)
  map_lie' {D E} := by
    apply WithConv.ext
    ext b
    change tangentFunctional B ⁅D, E⁆ b =
      (toConv (tangentFunctional B D) * toConv (tangentFunctional B E)).ofConv b -
        (toConv (tangentFunctional B E) * toConv (tangentFunctional B D)).ofConv b
    rw [tangent_convolution_mul, tangent_convolution_mul]
    exact map_sub Coalgebra.counit (D.val (E.val b)) (E.val (D.val b))

namespace RationalComodule

/-- Differentiation of a rational representation is a Lie algebra representation. -/
def lieAction (V : Type*) [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V] :
    AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (CompactHecke.comoduleAction V).toLieHom.comp tangentConvolution

@[simp] theorem lieAction_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] (D : AlgebraicGroupLieAlgebra ℂ B) (v : V) :
    lieAction V D v = TauCeti.Comodule.coactComponent (tangentFunctional B D) v := rfl

end RationalComodule
end ClassicalFPP
