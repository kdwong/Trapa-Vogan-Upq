import SharedGK.Modules.Basic
import ClassicalFPP.EnvelopingCoaction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.EnvelopingCoaction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g V : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Scalar extension of an enveloping action to the tensor algebra. -/
def extendAction (ρ : U →ₐ[ℂ] Module.End ℂ V) :
    U ⊗[ℂ] B →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] B) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map ρ (Algebra.lsmul ℂ ℂ B))

private theorem extendAction_tmul (ρ : U →ₐ[ℂ] Module.End ℂ V) (u : U) (b : B) (v : V) (c : B) :
    extendAction ρ (u ⊗ₜ[ℂ] b) (v ⊗ₜ[ℂ] c) = ρ u v ⊗ₜ[ℂ] (b * c) := by
  simp only [extendAction, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, Algebra.lsmul_apply]
  rfl

theorem extendAction_eq_combine (ρ : U →ₐ[ℂ] Module.End ℂ V)
    (x : U ⊗[ℂ] B) (y : V ⊗[ℂ] B) :
    extendAction ρ x y = (TensorProduct.lift ρ.toLinearMap).rTensor B
      (TauCeti.Comodule.tensorCombine (x ⊗ₜ[ℂ] y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hz]
  | tmul u b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, TensorProduct.tmul_add, hy, hz]
    | tmul v c =>
      rw [extendAction_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Rational covariance of a Lie action extends to its enveloping action. -/
theorem action_rational (d : TauCeti.Comodule ℂ B g) (hd : PreservesBracket d)
    (e : TauCeti.Comodule ℂ B V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : ∀ x v, e.coact (σ x v) = (TensorProduct.lift σ.toLinearMap).rTensor B
      (TauCeti.Comodule.tensorCombine (d.coact x ⊗ₜ[ℂ] e.coact v))) :
    letI := comodule d hd
    letI := e
    letI := TauCeti.Comodule.tensor ℂ B U V
    let ρ := UniversalEnvelopingAlgebra.lift ℂ σ
    (TensorProduct.lift ρ.toLinearMap).rTensor B ∘ₗ
      (TauCeti.Comodule.coact (R := ℂ) (C := B) (M := U ⊗[ℂ] V)) =
        e.coact.comp (TensorProduct.lift ρ.toLinearMap) := by
  let _ := comodule d hd
  let _ := e
  let _ := TauCeti.Comodule.tensor ℂ B U V
  let ρ := UniversalEnvelopingAlgebra.lift ℂ σ
  let D := algebraMap d hd
  let E := extendAction (B := B) ρ
  let A := TensorProduct.lift ρ.toLinearMap
  let a := TensorProduct.lift σ.toLinearMap
  let i := (ι : g →ₗ⁅ℂ⁆ U).toLinearMap
  have hA : A.comp (TensorProduct.map i (LinearMap.id : V →ₗ[ℂ] V)) = a := by
    apply TensorProduct.ext'
    intro x v
    exact LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ σ x) v
  have hgen (x : g) (v : V) : e.coact (ρ (ι x) v) = E (D (ι x)) (e.coact v) := by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, algebraMap_ι, extendAction_eq_combine, h]
    have hc := LinearMap.congr_fun
      (TauCeti.Comodule.tensorCombine_natural (C := B) i (LinearMap.id : V →ₗ[ℂ] V))
      (d.coact x ⊗ₜ[ℂ] e.coact v)
    change (TensorProduct.map i LinearMap.id).rTensor B
      (TauCeti.Comodule.tensorCombine (d.coact x ⊗ₜ[ℂ] e.coact v)) =
        TauCeti.Comodule.tensorCombine
          (TensorProduct.map (i.rTensor B) ((LinearMap.id : V →ₗ[ℂ] V).rTensor B)
            (d.coact x ⊗ₜ[ℂ] e.coact v)) at hc
    rw [TensorProduct.map_tmul, LinearMap.rTensor_id_apply] at hc
    rw [← hc, ← LinearMap.rTensor_comp_apply, hA]
  have he (u : U) (v : V) : e.coact (ρ u v) = E (D u) (e.coact v) := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» x => exact hgen x v
    | algebraMap c =>
      rw [ρ.commutes, D.commutes, E.commutes]
      exact e.coact.map_smul c v
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | mul u w hu hw => simp only [map_mul, Module.End.mul_apply, hu, hw]
  apply TensorProduct.ext'
  intro u v
  change A.rTensor B ((TauCeti.Comodule.tensor ℂ B U V).coact (u ⊗ₜ[ℂ] v)) = e.coact (ρ u v)
  rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, he]
  exact (extendAction_eq_combine ρ _ _).symm

end ClassicalFPP.EnvelopingCoaction
