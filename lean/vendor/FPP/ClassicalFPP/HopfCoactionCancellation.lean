import ClassicalFPP.RationalTwist
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V)

/-- Extend a coaction linearly over the coefficient algebra on the last factor. -/
def extendCoaction : V ⊗[ℂ] B →ₗ[ℂ] V ⊗[ℂ] B :=
  (LinearMap.mul' ℂ B).lTensor V ∘ₗ (TensorProduct.assoc ℂ V B B).toLinearMap ∘ₗ
    c.coact.rTensor B

theorem extendCoaction_tmul (v : V) (b : B) :
    extendCoaction c (v ⊗ₜ[ℂ] b) = shift V b (c.coact v) := by
  simp only [extendCoaction, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  generalize c.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul v a =>
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
    rfl

/-- The antipode cancels a coaction after extension on the coefficient factor. -/
theorem extendCoaction_antipode_coact (v : V) :
    extendCoaction c ((HopfAlgebra.antipode ℂ).lTensor V (c.coact v)) = v ⊗ₜ[ℂ] (1 : B) := by
  let _ := c
  let S : B →ₗ[ℂ] B := HopfAlgebra.antipode ℂ
  let a := TensorProduct.assoc ℂ V B B
  have hmove (w : V ⊗[ℂ] B) :
      a (c.coact.rTensor B (S.lTensor V w)) =
        (S.lTensor B).lTensor V (a (c.coact.rTensor B w)) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      generalize c.coact x = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x d => simp only [a, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  change (LinearMap.mul' ℂ B).lTensor V (a (c.coact.rTensor B (S.lTensor V (c.coact v)))) = _
  rw [hmove]
  have hco : a (c.coact.rTensor B (c.coact v)) =
      (Coalgebra.comul (R := ℂ)).lTensor V (c.coact v) := coassoc_apply v
  rw [hco, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  change ((LinearMap.mul' ℂ B) ∘ₗ (HopfAlgebra.antipode ℂ).lTensor B ∘ₗ
    Coalgebra.comul (R := ℂ)).lTensor V (c.coact v) = _
  rw [HopfAlgebra.mul_antipode_lTensor_comul, LinearMap.lTensor_comp_apply,
    lTensor_counit_coact]
  simp only [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]

end ClassicalFPP.RationalComodule

