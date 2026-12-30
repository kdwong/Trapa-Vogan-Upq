import ClassicalFPP.RegularHomTensor

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {C : Type*} [CommRing C] [HopfAlgebra ℂ C]

local notation "Points" => WithConv (C →ₐ[ℂ] ℂ)
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)

/-- Left translation on the coordinate algebra. -/
def leftTranslation (p : Points) : Module.End ℂ C :=
  (LinearMap.tensorComponent p.ofConv.toLinearMap).comp
    ((TensorProduct.comm ℂ C C).toLinearMap.comp Coalgebra.comul)

theorem leftTranslation_eval (p q : Points) (a : C) :
    q.ofConv (leftTranslation p a) = (p * q).ofConv a := by
  change _ = (toConv (p * q).ofConv.toLinearMap : WithConv (C →ₗ[ℂ] ℂ)) a
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_apply]
  change q.ofConv (LinearMap.tensorComponent p.ofConv.toLinearMap
    (TensorProduct.comm ℂ C C (Coalgebra.comul a))) = _
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul]

theorem regular_atPoint_eval (p q : Points) (a : C) :
    q.ofConv (atPoint p.ofConv (cr) a) = (q * p).ofConv a := by
  change _ = (toConv (q * p).ofConv.toLinearMap : WithConv (C →ₗ[ℂ] ℂ)) a
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_apply]
  change q.ofConv (LinearMap.tensorComponent p.ofConv.toLinearMap (Coalgebra.comul a)) = _
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

theorem leftTranslation_mul (hC : AlgebraicPointsSeparate C) (p : Points) (a b : C) :
    leftTranslation p (a * b) = leftTranslation p a * leftTranslation p b := by
  apply hC
  intro q
  let r : Points := toConv q
  change r.ofConv _ = r.ofConv _
  rw [leftTranslation_eval, map_mul, map_mul, leftTranslation_eval, leftTranslation_eval]

theorem leftTranslation_colinear (hC : AlgebraicPointsSeparate C) (p : Points) :
    (leftTranslation p).rTensor C ∘ₗ (cr).coact = (cr).coact ∘ₗ leftTranslation p := by
  apply colinear_of_algebraicPoints hC (c := cr) (d := cr)
  intro q a
  apply hC
  intro r
  let q' : Points := toConv q
  let r' : Points := toConv r
  change r'.ofConv (leftTranslation p (atPoint q'.ofConv (cr) a)) =
    r'.ofConv (atPoint q'.ofConv (cr) (leftTranslation p a))
  rw [leftTranslation_eval, regular_atPoint_eval, regular_atPoint_eval, leftTranslation_eval,
    mul_assoc]

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (e : TauCeti.Comodule ℂ C Y)
  (hC : AlgebraicPointsSeparate C)

/-- Compact translation on the regular-comodule Hom space is precomposition
by left translation on the coordinate algebra. -/
def regularHomAtPoint (p : Points) :
    letI := cr
    letI := e
    Module.End ℂ (Hom ℂ C C Y) := by
  let _ := cr
  let _ := e
  let L : Hom ℂ C C C := ⟨leftTranslation p, leftTranslation_colinear hC p⟩
  exact
    { toFun := fun F ↦ F.comp L
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }

@[simp] theorem regularHomAtPoint_apply (p : Points) :
    letI := cr
    letI := e
    ∀ (F : Hom ℂ C C Y) (a : C), regularHomAtPoint e hC p F a = F (leftTranslation p a) :=
  fun _ _ ↦ rfl

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (c : TauCeti.Comodule ℂ C U)

omit [FiniteDimensional ℂ U] in
theorem matrixCoefficient_atPoint (p : Points) (φ : Module.Dual ℂ U) (u : U) :
    letI := c
    p.ofConv (matrixCoefficient (C := C) φ u) = φ (atPoint p.ofConv c u) := by
  let _ := c
  rw [matrixCoefficient_def]
  change p.ofConv (TensorProduct.lid ℂ C (TensorProduct.map φ LinearMap.id (c.coact u))) =
    φ (LinearMap.tensorComponent p.ofConv.toLinearMap (c.coact u))
  generalize c.coact u = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v a => simp [LinearMap.tensorComponent_tmul, mul_comm]

/-- Left translation cancels the compact action on a contragredient matrix coefficient. -/
theorem leftTranslation_dual_matrixCoefficient (p : Points) (φ : Module.Dual ℂ U) (u : U) :
    letI := c
    leftTranslation p (matrixCoefficient (C := C) (atPoint p.ofConv (finiteDual c hC) φ) u) =
      matrixCoefficient (C := C) φ u := by
  let _ := c
  apply hC
  intro q
  let r : Points := toConv q
  change r.ofConv _ = r.ofConv _
  rw [leftTranslation_eval, matrixCoefficient_atPoint, finiteDual_atPoint,
    matrixCoefficient_atPoint, atPoint_convMul]
  change φ (atPoint (p⁻¹).ofConv c (atPoint p.ofConv c (atPoint r.ofConv c u))) = _
  rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]

local notation "s" => tensorCoaction (finiteDual c hC) e
local notation "I" => regularHomTensorDualEquiv c e hC
local notation "H" => Hom ℂ C C Y
local notation "ev" => LinearEquiv.trans (TensorProduct.comm ℂ Y (Module.Dual ℂ U))
  (dualTensorHomEquiv ℂ U Y)

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse regular-completion tensor comparison commutes with compact translation. -/
theorem regularHomTensorDualEquiv_symm_atPoint (p : Points) :
    letI := cr
    letI := e
    letI := s
    ∀ z : H ⊗[ℂ] Module.Dual ℂ U,
      (I).symm (TensorProduct.map (regularHomAtPoint e hC p)
        (atPoint p.ofConv (finiteDual c hC)) z) =
      regularHomAtPoint (s) hC p ((I).symm z) := by
  let _ := cr
  let _ := e
  let _ := s
  let _ := c
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul F φ =>
    rw [TensorProduct.map_tmul]
    apply Hom.ext
    intro a
    apply (ev).injective
    ext u
    have h₁ : (ev) ((I).symm
        (regularHomAtPoint e hC p F ⊗ₜ[ℂ] atPoint p.ofConv (finiteDual c hC) φ) a) u =
        regularHomAtPoint e hC p F
          (a * matrixCoefficient (C := C) (atPoint p.ofConv (finiteDual c hC) φ) u) :=
      regularHomTensorDualEquiv_symm_tmul_eval c e hC _ _ _ _
    have h₂ : (ev) ((I).symm (F ⊗ₜ[ℂ] φ) (leftTranslation p a)) u =
        F (leftTranslation p a * matrixCoefficient (C := C) φ u) :=
      regularHomTensorDualEquiv_symm_tmul_eval c e hC _ _ _ _
    have h₃ : regularHomAtPoint e hC p F
        (a * matrixCoefficient (C := C) (atPoint p.ofConv (finiteDual c hC) φ) u) =
        F (leftTranslation p a * matrixCoefficient (C := C) φ u) := by
      rw [regularHomAtPoint_apply, leftTranslation_mul hC,
        leftTranslation_dual_matrixCoefficient (c := c) (hC := hC)]
    exact h₁.trans (h₃.trans h₂.symm)

end ClassicalFPP.RationalComodule
