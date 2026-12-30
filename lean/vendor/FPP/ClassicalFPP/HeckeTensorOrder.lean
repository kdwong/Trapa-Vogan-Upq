import SharedGK.Modules.Basic
import ClassicalFPP.PairHeckeMultipliers
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.HeckeOperators

variable {C V E : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  (d : TauCeti.Comodule ℂ C V) (c : E →ₗ[ℂ] C →ₗ[ℂ] E)

private def transfer (μ : C →ₗ[ℂ] C) : V ⊗[ℂ] E →ₗ[ℂ] V ⊗[ℂ] E :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun v f ↦ TensorProduct.map LinearMap.id ((c f).comp μ) (d.coact v))
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_comp, TensorProduct.map_add_right, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_comp, TensorProduct.map_smul_right,
      LinearMap.smul_apply]))

private theorem transfer_tmul (μ : C →ₗ[ℂ] C) (v : V) (f : E) :
    transfer d c μ (v ⊗ₜ[ℂ] f) = TensorProduct.map LinearMap.id ((c f).comp μ) (d.coact v) := rfl

private theorem transfer_transfer_tmul
    (hc : ∀ f a b, c (c f a) b = c f (a * b))
    (μ ν : C →ₗ[ℂ] C) (v : V) (f : E) :
    transfer d c μ (transfer d c ν (v ⊗ₜ[ℂ] f)) =
      TensorProduct.map LinearMap.id
        (((c f).comp ((LinearMap.mul' ℂ C).comp (TensorProduct.map μ ν))).comp Coalgebra.comul)
        (d.coact v) := by
  let _ := d
  let a := TensorProduct.assoc ℂ V C C
  let m := (LinearMap.mul' ℂ C).comp (TensorProduct.map μ ν)
  let k := TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) ((c f).comp m)
  have hk (z : V ⊗[ℂ] C) :
      transfer d c μ (TensorProduct.map LinearMap.id ((c f).comp ν) z) =
        k (a (d.coact.rTensor C z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, transfer_tmul]
      generalize d.coact v = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul w e =>
        simp only [a, k, m, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
          LinearMap.id_apply, LinearMap.mul'_apply, hc, mul_comm (ν b) (μ e)]
  rw [transfer_tmul, hk]
  have hco : a (d.coact.rTensor C (d.coact v)) =
      (Coalgebra.comul (R := ℂ)).lTensor V (d.coact v) := coassoc_apply v
  rw [hco]
  change TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) ((c f).comp m)
    ((Coalgebra.comul (R := ℂ)).lTensor V (d.coact v)) = _
  rw [LinearMap.map_lTensor]

private theorem transfer_transfer_cancel
    (hc : ∀ f a b, c (c f a) b = c f (a * b)) (h₁ : ∀ f, c f 1 = f)
    (μ ν : C →ₗ[ℂ] C)
    (h : ((LinearMap.mul' ℂ C).comp (TensorProduct.map μ ν)).comp Coalgebra.comul =
      (Algebra.linearMap ℂ C).comp Coalgebra.counit) :
    (transfer d c μ).comp (transfer d c ν) = LinearMap.id := by
  let _ := d
  apply TensorProduct.ext'
  intro v f
  have he : (((c f).comp ((LinearMap.mul' ℂ C).comp (TensorProduct.map μ ν))).comp Coalgebra.comul) =
      (LinearMap.toSpanSingleton ℂ E f).comp Coalgebra.counit := by
    apply LinearMap.ext
    intro a
    have ha := LinearMap.congr_fun h a
    change (c f) (((LinearMap.mul' ℂ C).comp (TensorProduct.map μ ν)) (Coalgebra.comul a)) =
      Coalgebra.counit (R := ℂ) a • f
    rw [show ((LinearMap.mul' ℂ C).comp (TensorProduct.map μ ν)) (Coalgebra.comul a) =
        algebraMap ℂ C (Coalgebra.counit (R := ℂ) a) from ha, Algebra.algebraMap_eq_smul_one, map_smul, h₁]
  rw [LinearMap.comp_apply, transfer_transfer_tmul d c hc, he, ← LinearMap.map_lTensor,
    TauCeti.Comodule.lTensor_counit_coact, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.toSpanSingleton_apply_one]
  rfl

/-- Changing the order of an enveloping coefficient and a compact coefficient
is invertible. The inverse uses the antipode on the coaction. -/
def tensorOrderEquiv (hc : ∀ f a b, c (c f a) b = c f (a * b)) (h₁ : ∀ f, c f 1 = f) :
    V ⊗[ℂ] E ≃ₗ[ℂ] V ⊗[ℂ] E where
  toLinearMap := transfer d c LinearMap.id
  invFun := transfer d c (HopfAlgebra.antipode ℂ)
  left_inv := fun x ↦ LinearMap.congr_fun
    (transfer_transfer_cancel d c hc h₁ (HopfAlgebra.antipode ℂ) LinearMap.id
      (by simpa only [← LinearMap.rTensor_def, LinearMap.comp_assoc] using
        (HopfAlgebra.mul_antipode_rTensor_comul (R := ℂ) (A := C)))) x
  right_inv := fun x ↦ LinearMap.congr_fun
    (transfer_transfer_cancel d c hc h₁ LinearMap.id (HopfAlgebra.antipode ℂ)
      (by simpa only [← LinearMap.lTensor_def, LinearMap.comp_assoc] using
        (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := C)))) x

theorem tensorOrderEquiv_tmul (hc : ∀ f a b, c (c f a) b = c f (a * b))
    (h₁ : ∀ f, c f 1 = f) (v : V) (f : E) :
    tensorOrderEquiv d c hc h₁ (v ⊗ₜ[ℂ] f) = TensorProduct.map LinearMap.id (c f) (d.coact v) := by
  change transfer d c LinearMap.id (v ⊗ₜ[ℂ] f) = _
  rw [transfer_tmul, LinearMap.comp_id]

theorem tensorOrderEquiv_symm_tmul (hc : ∀ f a b, c (c f a) b = c f (a * b))
    (h₁ : ∀ f, c f 1 = f) (v : V) (f : E) :
    (tensorOrderEquiv d c hc h₁).symm (v ⊗ₜ[ℂ] f) =
      TensorProduct.map LinearMap.id ((c f).comp (HopfAlgebra.antipode ℂ)) (d.coact v) := rfl

end ClassicalFPP.HeckeOperators

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "π" => tensorQuotient D hD hfin P hP
local notation "c" => coefficientMap D hD hfin

private abbrev orderEquiv : U ⊗[ℂ] ℛ ≃ₗ[ℂ] U ⊗[ℂ] ℛ :=
  HeckeOperators.tensorOrderEquiv (C := C) (V := U) (E := ℛ) (EnvelopingCoaction.comodule P.adjoint hP) c
    (coefficientMap_comp D hD hfin) (coefficientMap_one D hD hfin)

/-- The compact factor in the differential quotient of the Hecke algebra. -/
def compactTensorQuotient : ℛ →ₗ[ℂ] algebra D hD hfin P hP :=
  (π).comp (TensorProduct.mk ℂ U ℛ 1)

@[simp] theorem compactTensorQuotient_apply (f : ℛ) :
    compactTensorQuotient D hD hfin P hP f = π (1 ⊗ₜ[ℂ] f) := rfl

/-- Hecke tensors with the enveloping factor placed on the right of the compact factor. -/
def rightTensorQuotient : U ⊗[ℂ] ℛ →ₗ[ℂ] algebra D hD hfin P hP :=
  (π).comp (orderEquiv D hD hfin P hP).toLinearMap

theorem rightTensorQuotient_surjective :
    Function.Surjective (rightTensorQuotient D hD hfin P hP) :=
  ((quotient_surjective D hD hfin P hP).comp (ofTensor_surjective D hD hfin P hP)).comp
    (orderEquiv D hD hfin P hP).surjective

@[simp] theorem rightTensorQuotient_tmul (u : U) (f : ℛ) :
    rightTensorQuotient D hD hfin P hP (u ⊗ₜ[ℂ] f) =
      rightEnvelopingQuotient D hD hfin P hP u (compactTensorQuotient D hD hfin P hP f) := by
  let e := tensorEquiv D hD hfin P hP
  let ρ := EnvelopingCoaction.algebraMap P.adjoint hP
  change π (orderEquiv D hD hfin P hP (u ⊗ₜ[ℂ] f)) =
    π (HeckeOperators.rightEnveloping (C := C) (R := ℛ) ρ c u (e.symm (e (1 ⊗ₜ[ℂ] f))))
  rw [LinearEquiv.symm_apply_apply, HeckeOperators.tensorOrderEquiv_tmul,
    HeckeOperators.rightEnveloping_tmul]
  change π (TensorProduct.map LinearMap.id (c f) (ρ u)) =
    π (TensorProduct.map (LinearMap.mul ℂ U 1) (c f) (ρ u))
  rw [show LinearMap.mul ℂ U 1 = LinearMap.id from LinearMap.ext one_mul]


/-- The invertible right ordering of weak Hecke tensors. -/
def rightTensorEquiv : U ⊗[ℂ] ℛ ≃ₗ[ℂ] (weakAlgebra D hD hfin P hP : Type _) :=
  (orderEquiv D hD hfin P hP).trans (tensorEquiv D hD hfin P hP)

local notation "O" => rightTensorEquiv D hD hfin P hP
local notation "θ" => ofTensor D hD hfin P hP
local notation "E" => tensorEquiv D hD hfin P hP
local notation "T" => U ⊗[ℂ] ℛ
local notation "ρ" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "R" => HeckeOperators.rightEnveloping (C := C) («R» := ℛ) ρ c

@[simp] theorem rightTensorEquiv_tmul (u : U) (f : ℛ) :
    O (u ⊗ₜ[ℂ] f) = rightEnveloping D hD hfin P hP u (θ (1 ⊗ₜ[ℂ] f)) := by
  change θ (orderEquiv D hD hfin P hP (u ⊗ₜ[ℂ] f)) = θ (R u ((E).symm ((E) (1 ⊗ₜ[ℂ] f))))
  rw [LinearEquiv.symm_apply_apply, HeckeOperators.tensorOrderEquiv_tmul,
    HeckeOperators.rightEnveloping_tmul]
  change θ (TensorProduct.map LinearMap.id (c f) (ρ u)) =
    θ (TensorProduct.map (LinearMap.mul ℂ U 1) (c f) (ρ u))
  rw [show LinearMap.mul ℂ U 1 = LinearMap.id from LinearMap.ext one_mul]

set_option maxHeartbeats 500000 in
/-- Right multiplication in right-ordered coordinates multiplies the enveloping coefficient. -/
theorem rightEnveloping_rightTensorEquiv (u : U) (z : T) :
    rightEnveloping D hD hfin P hP u (O z) =
      O (((LinearMap.mul ℂ U).flip u).rTensor ℛ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul v f =>
    change rightEnveloping D hD hfin P hP u (O (v ⊗ₜ[ℂ] f)) = O ((v * u) ⊗ₜ[ℂ] f)
    rw [rightTensorEquiv_tmul D hD hfin P hP v f, rightTensorEquiv_tmul D hD hfin P hP (v * u) f]
    change θ (R u ((E).symm ((E) (R v ((E).symm ((E) (1 ⊗ₜ[ℂ] f))))))) =
      θ (R (v * u) ((E).symm ((E) (1 ⊗ₜ[ℂ] f))))
    simp only [LinearEquiv.symm_apply_apply]
    have hm : R (v * u) = R u * R v :=
      @HeckeOperators.rightEnveloping_mul C U ℛ inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance ρ c
        (coefficientMap_comp D hD hfin) v u
    rw [hm, Module.End.mul_apply]


@[simp] theorem quotient_rightTensorEquiv (z : T) :
    quotient D hD hfin P hP (O z) = rightTensorQuotient D hD hfin P hP z := rfl


end ClassicalFPP.PairHecke
