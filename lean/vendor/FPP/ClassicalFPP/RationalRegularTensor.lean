import SharedGK.Modules.Basic
import ClassicalFPP.RationalFiniteDual

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.RationalComodule

variable {C V : Type*} [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ C V) (hC : AlgebraicPointsSeparate C)

local notation "Points" => WithConv (C →ₐ[ℂ] ℂ)
local notation "Cᵣ" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
private abbrev evalCoordinate (p : C →ₐ[ℂ] ℂ) : V ⊗[ℂ] C →ₗ[ℂ] V :=
  LinearMap.tensorComponent p.toLinearMap

/-- The diagonal tensor product of a rational module with the regular comodule. -/
abbrev regularTensorCoaction : TauCeti.Comodule ℂ C (V ⊗[ℂ] C) :=
  letI := c
  tensor ℂ C V C

private def regularTensorTranslate (σ : C →ₐ[ℂ] C) : V ⊗[ℂ] C →ₗ[ℂ] V ⊗[ℂ] C :=
  (LinearMap.mul' ℂ C).lTensor V ∘ₗ (TensorProduct.assoc ℂ V C C).toLinearMap ∘ₗ
    TensorProduct.map (σ.toLinearMap.lTensor V ∘ₗ c.coact) LinearMap.id

private theorem eval_regularTensorTranslate (σ : C →ₐ[ℂ] C) (p : C →ₐ[ℂ] ℂ)
    (z : V ⊗[ℂ] C) :
    evalCoordinate p (regularTensorTranslate c σ z) = atPoint (p.comp σ) c (evalCoordinate p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v a =>
    simp only [regularTensorTranslate, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.tensorComponent_tmul, map_smul]
    change evalCoordinate p ((LinearMap.mul' ℂ C).lTensor V
      ((TensorProduct.assoc ℂ V C C) (σ.toLinearMap.lTensor V (c.coact v) ⊗ₜ[ℂ] a))) =
      p a • LinearMap.tensorComponent (p.comp σ).toLinearMap (c.coact v)
    generalize c.coact v = d
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, smul_add, hz, hw]
    | tmul w b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, LinearMap.mul'_apply,
        LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
      rw [map_mul, mul_comm (p (σ b)), mul_smul]

/-- Trivialize the diagonal tensor action on the regular coordinate factor.
The forward map takes the value at a point and applies that point to the vector. -/
def regularTensorEquiv : V ⊗[ℂ] C ≃ₗ[ℂ] V ⊗[ℂ] C where
  __ := regularTensorTranslate c (AlgHom.id ℂ C)
  invFun := regularTensorTranslate c (HopfAlgebra.antipodeAlgHom ℂ C)
  left_inv z := by
    apply tensor_eq_of_algebraicPoints hC
    intro p
    change evalCoordinate p (regularTensorTranslate c (HopfAlgebra.antipodeAlgHom ℂ C)
      (regularTensorTranslate c (AlgHom.id ℂ C) z)) = evalCoordinate p z
    rw [eval_regularTensorTranslate, eval_regularTensorTranslate]
    let q : Points := toConv p
    change atPoint (q⁻¹).ofConv c (atPoint q.ofConv c (evalCoordinate p z)) = evalCoordinate p z
    rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  right_inv z := by
    apply tensor_eq_of_algebraicPoints hC
    intro p
    change evalCoordinate p (regularTensorTranslate c (AlgHom.id ℂ C)
      (regularTensorTranslate c (HopfAlgebra.antipodeAlgHom ℂ C) z)) = evalCoordinate p z
    rw [eval_regularTensorTranslate, eval_regularTensorTranslate]
    let q : Points := toConv p
    change atPoint q.ofConv c (atPoint (q⁻¹).ofConv c (evalCoordinate p z)) = evalCoordinate p z
    rw [← atPoint_convMul, mul_inv_cancel, atPoint_convOne]

theorem regularTensorEquiv_eval (p : C →ₐ[ℂ] ℂ) (z : V ⊗[ℂ] C) :
    evalCoordinate p (regularTensorEquiv c hC z) = atPoint p c (evalCoordinate p z) :=
  eval_regularTensorTranslate c (AlgHom.id ℂ C) p z

theorem regularTensorEquiv_symm_eval (p : Points) (z : V ⊗[ℂ] C) :
    evalCoordinate p.ofConv ((regularTensorEquiv c hC).symm z) = atPoint (p⁻¹).ofConv c (evalCoordinate p.ofConv z) :=
  eval_regularTensorTranslate c (HopfAlgebra.antipodeAlgHom ℂ C) p.ofConv z

private theorem eval_regular_atPoint (p q : Points) (a : C) :
    p.ofConv (atPoint q.ofConv (Cᵣ) a) = (p * q).ofConv a := by
  change p.ofConv (LinearMap.tensorComponent q.ofConv.toLinearMap (Coalgebra.comul (R := ℂ) a)) = _
  change _ = (toConv (p * q).ofConv.toLinearMap : WithConv (C →ₗ[ℂ] ℂ)) a
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := ℂ) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y => simp [mul_comm]

/-- Evaluation after a cofree compact action is evaluation at the product of the two points. -/
theorem tensorComponent_atPoint_cofree (p q : Points) (z : V ⊗[ℂ] C) :
    LinearMap.tensorComponent p.ofConv.toLinearMap (atPoint q.ofConv (cofree (B := C) (H := V)) z) =
      LinearMap.tensorComponent (p * q).ofConv.toLinearMap z := by
  let c₀ := TauCeti.Comodule.trivial (R := ℂ) (C := C) (M := V)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v a =>
    change evalCoordinate p.ofConv (atPoint q.ofConv (cofree (B := C) (H := V)) (v ⊗ₜ[ℂ] a)) = _
    rw [show atPoint q.ofConv (cofree (B := C) (H := V)) (v ⊗ₜ[ℂ] a) =
      atPoint q.ofConv c₀ v ⊗ₜ[ℂ] atPoint q.ofConv (Cᵣ) a from
        atPoint_tensor q.ofConv c₀ (Cᵣ) v a]
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, eval_regular_atPoint]
    congr 1
    change LinearMap.tensorComponent q.ofConv.toLinearMap (v ⊗ₜ[ℂ] (1 : C)) = v
    simp [LinearMap.tensorComponent_tmul]

/-- The diagonal regular tensor is cofree on the underlying vector space. -/
theorem regularTensorEquiv_colinear :
    (regularTensorEquiv c hC).toLinearMap.rTensor C ∘ₗ (regularTensorCoaction c).coact =
      (cofree (B := C) (H := V)).coact ∘ₗ (regularTensorEquiv c hC).toLinearMap := by
  apply colinear_of_algebraicPoints hC
  intro p z
  let q : Points := toConv p
  change regularTensorEquiv c hC (atPoint q.ofConv (regularTensorCoaction c) z) =
    atPoint q.ofConv (cofree (B := C) (H := V)) (regularTensorEquiv c hC z)
  apply tensor_eq_of_algebraicPoints hC
  intro r
  let s : Points := toConv r
  change evalCoordinate s.ofConv _ = evalCoordinate s.ofConv _
  rw [regularTensorEquiv_eval, tensorComponent_atPoint_cofree, regularTensorEquiv_eval]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul v a =>
    rw [show atPoint q.ofConv (regularTensorCoaction c) (v ⊗ₜ[ℂ] a) =
      atPoint q.ofConv c v ⊗ₜ[ℂ] atPoint q.ofConv (Cᵣ) a from
        atPoint_tensor q.ofConv c (Cᵣ) v a]
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, eval_regular_atPoint,
      map_smul, atPoint_convMul]

/-- Contracting the regular tensor comparison gives multiplication by a
matrix coefficient of the finite coefficient module. -/
theorem regularTensorEquiv_matrixCoefficient (φ : Module.Dual ℂ V) (v : V) (a : C) :
    letI := c
    TensorProduct.lid ℂ C
      (TensorProduct.map φ LinearMap.id (regularTensorEquiv c hC (v ⊗ₜ[ℂ] a))) =
        a * matrixCoefficient (C := C) φ v := by
  let _ := c
  change TensorProduct.lid ℂ C
    (TensorProduct.map φ LinearMap.id
      (regularTensorTranslate c (AlgHom.id ℂ C) (v ⊗ₜ[ℂ] a))) = _
  simp only [regularTensorTranslate, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, matrixCoefficient_def, AlgHom.toLinearMap_id,
    LinearMap.lTensor_id, LinearMap.id_apply]
  change TensorProduct.lid ℂ C
    (TensorProduct.map φ LinearMap.id
      ((LinearMap.mul' ℂ C).lTensor V
        ((TensorProduct.assoc ℂ V C C) (c.coact v ⊗ₜ[ℂ] a)))) =
      a * TensorProduct.lid ℂ C (TensorProduct.map φ LinearMap.id (c.coact v))
  generalize c.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [TensorProduct.add_tmul, map_add, mul_add, hx, hy]
  | tmul w b =>
    simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
      Algebra.smul_def]
    ring

end ClassicalFPP.RationalComodule
