import ClassicalFPP.RationalRegularTensor
import ClassicalFPP.RationalFiniteDual

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {C U X Y : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (c : TauCeti.Comodule ℂ C U) (d : TauCeti.Comodule ℂ C X)
  (e : TauCeti.Comodule ℂ C Y) (hC : AlgebraicPointsSeparate C)

local notation "Points" => WithConv (C →ₐ[ℂ] ℂ)

/-- The diagonal tensor product of two specified rational coactions. -/
abbrev tensorCoaction : TauCeti.Comodule ℂ C (X ⊗[ℂ] U) :=
  letI := d
  letI := c
  tensor ℂ C X U

private abbrev dualTensorEval : Y ⊗[ℂ] Module.Dual ℂ U ≃ₗ[ℂ] (U →ₗ[ℂ] Y) :=
  (TensorProduct.comm ℂ Y (Module.Dual ℂ U)).trans (dualTensorHomEquiv ℂ U Y)

private theorem dualTensorEval_tmul (y : Y) (φ : Module.Dual ℂ U) (u : U) :
    dualTensorEval (y ⊗ₜ[ℂ] φ) u = φ u • y := by
  simp [dualTensorEval, dualTensorHom_apply]

local notation "E" => dualTensorEval (U := U) (Y := Y)
local notation "t" => tensorCoaction c d
local notation "s" => tensorCoaction (finiteDual c hC) e

private theorem dualTensorEval_atPoint (p : Points) (z : Y ⊗[ℂ] Module.Dual ℂ U) (u : U) :
    E (atPoint p.ofConv (s) z) u =
      atPoint p.ofConv e (E z (atPoint (p⁻¹).ofConv c u)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul y φ =>
    rw [show atPoint p.ofConv (s) (y ⊗ₜ[ℂ] φ) =
      atPoint p.ofConv e y ⊗ₜ[ℂ] atPoint p.ofConv (finiteDual c hC) φ from
        atPoint_tensor p.ofConv e (finiteDual c hC) y φ]
    simp only [dualTensorEval_tmul, finiteDual_atPoint, map_smul]

/-- The rational tensor-Hom adjunction for a finite-dimensional coefficient. -/
def tensorHomEquiv :
    letI := t
    letI := e
    letI := d
    letI := s
    Hom ℂ C (X ⊗[ℂ] U) Y ≃ₗ[ℂ] Hom ℂ C X (Y ⊗[ℂ] Module.Dual ℂ U) := by
  let _ := t
  let _ := e
  let _ := d
  let _ := s
  let L (f : Hom ℂ C (X ⊗[ℂ] U) Y) : X →ₗ[ℂ] Y ⊗[ℂ] Module.Dual ℂ U :=
    (E).symm.toLinearMap.comp (TensorProduct.curry f.toLinearMap)
  have hL (f : Hom ℂ C (X ⊗[ℂ] U) Y) (x : X) (u : U) :
      E (L f x) u = f (x ⊗ₜ[ℂ] u) := by
    change E ((E).symm (TensorProduct.curry f.toLinearMap x)) u = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let M (f : Hom ℂ C X (Y ⊗[ℂ] Module.Dual ℂ U)) : X ⊗[ℂ] U →ₗ[ℂ] Y :=
    TensorProduct.lift ((E).toLinearMap.comp f.toLinearMap)
  have hM (f : Hom ℂ C X (Y ⊗[ℂ] Module.Dual ℂ U)) (x : X) (u : U) :
      M f (x ⊗ₜ[ℂ] u) = E (f x) u := rfl
  refine
    { toFun := fun f ↦ ⟨L f, ?_⟩
      invFun := fun f ↦ ⟨M f, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · apply colinear_of_algebraicPoints hC (c := d) (d := s)
    intro p x
    let q : Points := toConv p
    apply (E).injective
    ext u
    rw [hL, dualTensorEval_atPoint, hL]
    have h := atPoint_natural q.ofConv f.toLinearMap f.map_coact
      (x ⊗ₜ[ℂ] atPoint (q⁻¹).ofConv c u)
    rw [show atPoint q.ofConv (t) (x ⊗ₜ[ℂ] atPoint (q⁻¹).ofConv c u) =
      atPoint q.ofConv d x ⊗ₜ[ℂ] atPoint q.ofConv c (atPoint (q⁻¹).ofConv c u) from
        atPoint_tensor q.ofConv d c x (atPoint (q⁻¹).ofConv c u),
      ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at h
    exact h.symm
  · intro f g
    apply Hom.ext
    intro x
    apply (E).injective
    ext u
    change E (L (f + g) x) u = E (L f x + L g x) u
    simp only [map_add, LinearMap.add_apply, hL]
    rfl
  · intro a f
    apply Hom.ext
    intro x
    apply (E).injective
    ext u
    change E (L (a • f) x) u = E (a • L f x) u
    simp only [map_smul, LinearMap.smul_apply, hL]
    rfl
  · apply colinear_of_algebraicPoints hC (c := t) (d := e)
    intro p z
    let q : Points := toConv p
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x u =>
      rw [show atPoint q.ofConv (t) (x ⊗ₜ[ℂ] u) =
        atPoint q.ofConv d x ⊗ₜ[ℂ] atPoint q.ofConv c u from
          atPoint_tensor q.ofConv d c x u, hM, hM]
      have hf : f (atPoint q.ofConv d x) = atPoint q.ofConv (s) (f x) :=
        (atPoint_natural q.ofConv f.toLinearMap f.map_coact x).symm
      rw [hf, dualTensorEval_atPoint, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  · intro f
    apply Hom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x u => exact hL f x u
  · intro f
    apply Hom.ext
    intro x
    apply (E).injective
    ext u
    exact hL _ x u

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule
section Precomposition

variable {C V W Y : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y]
  (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C W)
  (e : TauCeti.Comodule ℂ C Y) (hC : AlgebraicPointsSeparate C)

/-- Precomposition by an equivariant linear equivalence. -/
def homPrecompEquiv (L : V ≃ₗ[ℂ] W)
    (hL : L.toLinearMap.rTensor C ∘ₗ c.coact = d.coact ∘ₗ L.toLinearMap) :
    letI := c
    letI := d
    letI := e
    Hom ℂ C W Y ≃ₗ[ℂ] Hom ℂ C V Y := by
  let _ := c
  let _ := d
  let _ := e
  have hi : L.symm.toLinearMap.rTensor C ∘ₗ d.coact = c.coact ∘ₗ L.symm.toLinearMap := by
    apply colinear_of_algebraicPoints hC (c := d) (d := c)
    intro p w
    apply L.injective
    change L (L.symm (atPoint p d w)) = L (atPoint p c (L.symm w))
    rw [L.apply_symm_apply]
    exact (congrArg (atPoint p d) (L.apply_symm_apply w)).symm.trans
      (atPoint_natural p L.toLinearMap hL (L.symm w))
  let i : Hom ℂ C V W := ⟨L.toLinearMap, hL⟩
  let j : Hom ℂ C W V := ⟨L.symm.toLinearMap, hi⟩
  exact
    { toFun := fun f ↦ f.comp i
      invFun := fun f ↦ f.comp j
      left_inv := fun f ↦ Hom.ext fun w ↦ congrArg f (L.apply_symm_apply w)
      right_inv := fun f ↦ Hom.ext fun v ↦ congrArg f (L.symm_apply_apply v)
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }

include hC in
/-- Interchanging the two factors preserves the diagonal coaction. -/
theorem tensorComm_colinear :
    (TensorProduct.comm ℂ V W).toLinearMap.rTensor C ∘ₗ (tensorCoaction d c).coact =
      (tensorCoaction c d).coact ∘ₗ (TensorProduct.comm ℂ V W).toLinearMap := by
  apply colinear_of_algebraicPoints hC (c := tensorCoaction d c) (d := tensorCoaction c d)
  intro p z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w =>
    rw [show atPoint p (tensorCoaction d c) (v ⊗ₜ[ℂ] w) =
      atPoint p c v ⊗ₜ[ℂ] atPoint p d w from atPoint_tensor p c d v w]
    change atPoint p d w ⊗ₜ[ℂ] atPoint p c v =
      atPoint p (tensorCoaction c d) (w ⊗ₜ[ℂ] v)
    exact (atPoint_tensor p d c w v).symm

end Precomposition

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule
variable {C U Y : Type*} [CommRing C] [Bialgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
  (e : TauCeti.Comodule ℂ C Y)

local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "cf" => cofree (B := C) (H := U)

set_option backward.isDefEq.respectTransparency false in
private def cofreeInsertion (u : U) :
    letI := cr
    letI := cf
    Hom ℂ C C (U ⊗[ℂ] C) := by
  let _ := cr
  let _ := cf
  let L := TensorProduct.mk ℂ U C u
  refine ⟨L, ?_⟩
  ext a
  change L.rTensor C ((cr).coact a) = (cf).coact (u ⊗ₜ[ℂ] a)
  rw [cofree_coact, LinearMap.lTensor_tmul]
  change L.rTensor C (Coalgebra.comul a) =
    (TensorProduct.assoc ℂ U C C).symm (u ⊗ₜ[ℂ] Coalgebra.comul a)
  generalize Coalgebra.comul (R := ℂ) a = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | tmul a b => rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Maps from a cofree tensor to a rational module are linear families of
equivariant maps from the regular coordinate comodule. -/
def cofreeHomEquiv :
    letI := cr
    letI := cf
    letI := e
    Hom ℂ C (U ⊗[ℂ] C) Y ≃ₗ[ℂ] (U →ₗ[ℂ] Hom ℂ C C Y) := by
  let _ := cr
  let _ := cf
  let _ := e
  let L (f : Hom ℂ C (U ⊗[ℂ] C) Y) : U →ₗ[ℂ] Hom ℂ C C Y :=
    { toFun := fun u ↦ f.comp (cofreeInsertion u)
      map_add' := fun u v ↦ Hom.ext fun a ↦ by
        change f ((u + v) ⊗ₜ[ℂ] a) = f (u ⊗ₜ[ℂ] a) + f (v ⊗ₜ[ℂ] a)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun t u ↦ Hom.ext fun a ↦ by
        change f ((t • u) ⊗ₜ[ℂ] a) = t • f (u ⊗ₜ[ℂ] a)
        rw [← TensorProduct.smul_tmul', map_smul] }
  let M (f : U →ₗ[ℂ] Hom ℂ C C Y) : U ⊗[ℂ] C →ₗ[ℂ] Y :=
    TensorProduct.lift
      { toFun := fun u ↦ (f u).toLinearMap
        map_add' := fun _ _ ↦ congrArg Hom.toLinearMap (map_add f _ _)
        map_smul' := fun _ _ ↦ congrArg Hom.toLinearMap (map_smul f _ _) }
  have hM (f : U →ₗ[ℂ] Hom ℂ C C Y) (u : U) (a : C) :
      M f (u ⊗ₜ[ℂ] a) = f u a := rfl
  refine
    { toFun := L
      invFun := fun f ↦ ⟨M f, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Hom.ext fun _ ↦ rfl }
  · apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u a =>
      change (M f).rTensor C ((cf).coact (u ⊗ₜ[ℂ] a)) = e.coact (f u a)
      have hi := (cofreeInsertion u).map_coact_apply a
      change (TensorProduct.mk ℂ U C u).rTensor C (Coalgebra.comul a) =
        (cf).coact (u ⊗ₜ[ℂ] a) at hi
      rw [← hi, ← LinearMap.rTensor_comp_apply]
      exact (f u).map_coact_apply a
  · intro f
    apply Hom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u a => rfl
  · intro f
    apply LinearMap.ext
    intro u
    exact Hom.ext fun a ↦ rfl


end ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule
section RegularTensorHom

variable {C U Y : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Y] [Module ℂ Y]
  (c : TauCeti.Comodule ℂ C U) (e : TauCeti.Comodule ℂ C Y)
  (hC : AlgebraicPointsSeparate C)

local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "cf" => cofree (B := C) (H := U)
local notation "s" => tensorCoaction (finiteDual c hC) e

/-- Tensoring by a finite contragredient commutes with the regular-comodule Hom space. -/
def regularHomTensorDualEquiv :
    letI := cr
    letI := e
    letI := s
    Hom ℂ C C (Y ⊗[ℂ] Module.Dual ℂ U) ≃ₗ[ℂ]
      (Hom ℂ C C Y) ⊗[ℂ] Module.Dual ℂ U := by
  let _ := cr
  let _ := e
  let _ := s
  let a := (tensorHomEquiv c (cr) e hC).symm
  let b := homPrecompEquiv (tensorCoaction (cr) c) (tensorCoaction c (cr)) e hC
    (TensorProduct.comm ℂ U C) (tensorComm_colinear c (cr) hC)
  let d := (homPrecompEquiv (tensorCoaction (cr) c) (cf) e hC
    (regularTensorEquiv c hC) (regularTensorEquiv_colinear c hC)).symm
  let f := cofreeHomEquiv (U := U) e
  let H := Hom ℂ C C Y
  let g : (U →ₗ[ℂ] H) ≃ₗ[ℂ] H ⊗[ℂ] Module.Dual ℂ U :=
    (dualTensorHomEquiv ℂ U H).symm.trans (TensorProduct.comm ℂ (Module.Dual ℂ U) H)
  exact a.trans (b.trans (d.trans (f.trans g)))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an elementary tensor, the inverse completion comparison is given by
multiplication by a matrix coefficient. -/
theorem regularHomTensorDualEquiv_symm_tmul_eval :
    letI := cr
    letI := e
    letI := s
    letI := c
    ∀ (F : Hom ℂ C C Y) (φ : Module.Dual ℂ U) (a : C) (u : U),
      dualTensorEval (((regularHomTensorDualEquiv c e hC).symm (F ⊗ₜ[ℂ] φ)) a) u =
        F (a * matrixCoefficient (C := C) φ u) := by
  let _ := cr
  let _ := e
  let _ := s
  let _ := c
  intro F φ a u
  let L : U ⊗[ℂ] C →ₗ[ℂ] Y := TensorProduct.lift (φ.smulRight F.toLinearMap)
  change dualTensorEval ((dualTensorEval).symm
    (TensorProduct.curry
      ((L.comp (regularTensorEquiv c hC).toLinearMap).comp
        (TensorProduct.comm ℂ C U).toLinearMap) a)) u = _
  rw [LinearEquiv.apply_symm_apply]
  change L (regularTensorEquiv c hC (u ⊗ₜ[ℂ] a)) = _
  have hL : L = F.toLinearMap.comp
      ((TensorProduct.lid ℂ C).toLinearMap.comp (TensorProduct.map φ LinearMap.id)) := by
    apply TensorProduct.ext'
    intro v b
    change φ v • F b = F (φ v • b)
    exact (map_smul F.toLinearMap (φ v) b).symm
  rw [hL]
  change F (TensorProduct.lid ℂ C
    (TensorProduct.map φ LinearMap.id (regularTensorEquiv c hC (u ⊗ₜ[ℂ] a)))) = _
  exact congrArg F (regularTensorEquiv_matrixCoefficient c hC φ u a)

end RegularTensorHom

end ClassicalFPP.RationalComodule
