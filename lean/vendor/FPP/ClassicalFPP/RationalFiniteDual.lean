import ClassicalFPP.RationalCofree
import ClassicalFPP.RationalPointSeparation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

open scoped TensorProduct RingTheory.LinearMap
open TauCeti.Comodule WithConv
open ClassicalFPP.CompactHecke (comoduleAction)

namespace ClassicalFPP.RationalComodule

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

theorem atPoint_convMul (c : TauCeti.Comodule ℂ B V) (p q : Points) (v : V) :
    atPoint (p * q).ofConv c v = atPoint p.ofConv c (atPoint q.ofConv c v) := by
  let _ := c
  have h := (comoduleAction (C := B) V).map_mul (toConv p.ofConv.toLinearMap) (toConv q.ofConv.toLinearMap)
  rw [← AlgHom.toLinearMap_convMul] at h
  exact LinearMap.congr_fun h v

@[simp] theorem atPoint_convOne (c : TauCeti.Comodule ℂ B V) (v : V) :
    atPoint (1 : Points).ofConv c v = v := by
  let _ := c
  have h := (comoduleAction (C := B) V).map_one
  rw [← AlgHom.toLinearMap_convOne] at h
  exact LinearMap.congr_fun h v

variable [FiniteDimensional ℂ V] (c : TauCeti.Comodule ℂ B V)

local notation "Vᵛ" => Module.Dual ℂ V
local notation "E" => dualTensorHomEquiv ℂ V B

private def dualCoactionMap : Vᵛ →ₗ[ℂ] Vᵛ ⊗[ℂ] B :=
  letI := c
  (E).symm.toLinearMap.comp
    (((HopfAlgebra.antipode ℂ (A := B)).compRight ℂ).comp (matrixCoefficientBilinear (C := B)))

private theorem dualTensorHom_component (p : B →ₗ[ℂ] ℂ) (z : Vᵛ ⊗[ℂ] B) (v : V) :
    p (E z v) = LinearMap.tensorComponent p z v := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul f b =>
    change p (dualTensorHom ℂ V B (f ⊗ₜ[ℂ] b) v) = _
    simp [dualTensorHom_apply, LinearMap.tensorComponent_tmul, mul_comm]

local notation "J" => dualCoactionMap c

private theorem dualCoactionMap_component (p : B →ₗ[ℂ] ℂ) (f : Vᵛ) (v : V) :
    LinearMap.tensorComponent p (J f) v =
      f (LinearMap.tensorComponent (p.comp (HopfAlgebra.antipode ℂ)) (c.coact v)) := by
  rw [← dualTensorHom_component]
  have h : E (J f) = (HopfAlgebra.antipode ℂ).comp (by
      letI := c
      exact matrixCoefficientLinear (C := B) f) := (E).apply_symm_apply _
  rw [h]
  let _ := c
  simp only [LinearMap.comp_apply, matrixCoefficientLinear_apply, matrixCoefficient_def]
  generalize c.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x a =>
    simp [LinearMap.tensorComponent_tmul, mul_comm]

private theorem dualCoactionMap_atPoint (p : Points) (f : Vᵛ) (v : V) :
    LinearMap.tensorComponent p.ofConv.toLinearMap (J f) v = f (atPoint (p⁻¹).ofConv c v) :=
  dualCoactionMap_component c p.ofConv.toLinearMap f v

private theorem translation_apply (p q : Points) (b : B) :
    q.ofConv (LinearMap.tensorComponent p.ofConv.toLinearMap (Coalgebra.comul b)) = (q * p).ofConv b := by
  change _ = (toConv (q * p).ofConv.toLinearMap).ofConv b
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := ℂ) b = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, LinearMap.mul'_apply, mul_comm]

private theorem dualTensorHom_cofree_atPoint (p q : Points) (z : Vᵛ ⊗[ℂ] B) (v : V) :
    q.ofConv (E (atPoint p.ofConv (cofree (B := B) (H := Vᵛ)) z) v) = (q * p).ofConv (E z v) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f b =>
    have h : atPoint p.ofConv (cofree (B := B) (H := Vᵛ)) (f ⊗ₜ[ℂ] b) =
        f ⊗ₜ[ℂ] LinearMap.tensorComponent p.ofConv.toLinearMap (Coalgebra.comul b) := by
      change LinearMap.tensorComponent p.ofConv.toLinearMap
        ((cofree (B := B) (H := Vᵛ)).coact (f ⊗ₜ[ℂ] b)) = _
      rw [cofree_coact, LinearMap.lTensor_tmul]
      generalize Coalgebra.comul (R := ℂ) b = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul a b =>
        simp [LinearMap.tensorComponent_tmul, TensorProduct.tmul_smul]
    rw [h]
    change q.ofConv (dualTensorHom ℂ V B _ v) = (q * p).ofConv (dualTensorHom ℂ V B _ v)
    simp only [dualTensorHom_apply, map_smul, translation_apply]

variable (hB : AlgebraicPointsSeparate B)

include hB in
private theorem dualCoactionMap_cofree (f : Vᵛ) :
    (J).rTensor B (J f) = (cofree (B := B) (H := Vᵛ)).coact (J f) := by
  apply tensor_eq_of_algebraicPoints hB
  intro p
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  change J (LinearMap.tensorComponent p.toLinearMap (J f)) =
    atPoint p (cofree (B := B) (H := Vᵛ)) (J f)
  apply (E).injective
  apply LinearMap.ext
  intro v
  apply hB
  intro q
  let p' : Points := toConv p
  let q' : Points := toConv q
  change q'.ofConv (E (J (LinearMap.tensorComponent p'.ofConv.toLinearMap (J f))) v) =
    q'.ofConv (E (atPoint p'.ofConv (cofree (B := B) (H := Vᵛ)) (J f)) v)
  rw [dualTensorHom_cofree_atPoint]
  change q'.ofConv.toLinearMap (E (J (LinearMap.tensorComponent p'.ofConv.toLinearMap (J f))) v) =
    (q' * p').ofConv.toLinearMap (E (J f) v)
  rw [dualTensorHom_component, dualTensorHom_component,
    dualCoactionMap_atPoint, dualCoactionMap_atPoint, dualCoactionMap_atPoint, ← atPoint_convMul, mul_inv_rev]

/-- The contragredient rational coaction on a finite-dimensional comodule. -/
@[instance_reducible]
def finiteDual : TauCeti.Comodule ℂ B Vᵛ where
  coact := J
  coassoc := by
    apply LinearMap.ext
    intro f
    change TensorProduct.assoc ℂ Vᵛ B B ((J).rTensor B (J f)) = (Coalgebra.comul (R := ℂ)).lTensor Vᵛ (J f)
    rw [dualCoactionMap_cofree c hB, cofree_coact, LinearEquiv.apply_symm_apply]
  lTensor_counit_comp_coact := by
    apply LinearMap.ext
    intro f
    apply (TensorProduct.rid ℂ Vᵛ).injective
    change LinearMap.tensorComponent (Coalgebra.counit (R := ℂ)) (J f) =
      (TensorProduct.rid ℂ Vᵛ) (f ⊗ₜ[ℂ] (1 : ℂ))
    rw [TensorProduct.rid_tmul, one_smul]
    apply LinearMap.ext
    intro v
    change LinearMap.tensorComponent (1 : Points).ofConv.toLinearMap (J f) v = f v
    rw [dualCoactionMap_atPoint, inv_one, atPoint_convOne]

/-- An arbitrary coefficient functional on the contragredient coaction acts
by transposing the coefficient functional composed with the antipode. -/
theorem finiteDual_component (p : B →ₗ[ℂ] ℂ) (f : Vᵛ) (v : V) :
    LinearMap.tensorComponent p ((finiteDual c hB).coact f) v =
      f (LinearMap.tensorComponent (p.comp (HopfAlgebra.antipode ℂ)) (c.coact v)) :=
  dualCoactionMap_component c p f v

@[simp] theorem finiteDual_atPoint (p : Points) (f : Vᵛ) (v : V) :
    atPoint p.ofConv (finiteDual c hB) f v = f (atPoint (p⁻¹).ofConv c v) :=
  dualCoactionMap_atPoint c p f v

/-- Differentiating the antipode at the identity negates the tangent functional. -/
theorem tangentFunctional_comp_antipode (D : AlgebraicGroupLieAlgebra ℂ B) :
    (tangentFunctional B D).comp (HopfAlgebra.antipode ℂ) = -tangentFunctional B D := by
  let ψ := tangentFunctional B D
  let S : B →ₗ[ℂ] B := HopfAlgebra.antipode ℂ
  let counitMap : B →ₗ[ℂ] ℂ := Coalgebra.counit
  have h (z : B ⊗[ℂ] B) :
      ψ (LinearMap.mul' ℂ B (S.rTensor B z)) =
        ψ (S (LinearMap.tensorComponent counitMap z)) + ψ (TensorProduct.lid ℂ B (counitMap.rTensor B z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.tensorComponent_tmul,
        TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      change tangentFunctional B D (HopfAlgebra.antipode ℂ a * b) =
        Coalgebra.counit b * tangentFunctional B D (HopfAlgebra.antipode ℂ a) +
          Coalgebra.counit a * tangentFunctional B D b
      rw [tangentFunctional_mul, HopfAlgebra.counit_antipode, mul_comm (tangentFunctional B D _) (Coalgebra.counit b)]
  apply LinearMap.ext
  intro b
  have hb := h (Coalgebra.comul (R := ℂ) b)
  have hε : LinearMap.tensorComponent counitMap (Coalgebra.comul (R := ℂ) b) = b := by
    rw [LinearMap.tensorComponent_def, LinearMap.comp_apply]
    simp only [counitMap, Coalgebra.lTensor_counit_comul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul]
  have hψ : ψ 1 = 0 := by
    change Coalgebra.counit (D.val 1) = 0
    simp
  change ψ (S b) = -ψ b
  apply eq_neg_iff_add_eq_zero.mpr
  rw [hε] at hb
  dsimp only [counitMap, S] at hb
  rw [Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul,
    HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    hψ, smul_zero] at hb
  exact hb.symm

theorem finiteDual_differential (D : AlgebraicGroupLieAlgebra ℂ B) (f : Vᵛ) (v : V) :
    letI := finiteDual c hB
    coactComponent (tangentFunctional B D) f v =
      -f (LinearMap.tensorComponent (tangentFunctional B D) (c.coact v)) := by
  change LinearMap.tensorComponent (tangentFunctional B D) (J f) v = _
  rw [dualCoactionMap_component, tangentFunctional_comp_antipode]
  generalize c.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add] at *
    rw [ha, hb, neg_add]
  | tmul x a =>
    simp [LinearMap.tensorComponent_tmul]

end ClassicalFPP.RationalComodule
