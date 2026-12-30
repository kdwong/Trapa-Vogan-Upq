import SharedGK.Modules.Basic
import ClassicalFPP.CompactHeckeAction
import ClassicalFPP.EnvelopingActionCoaction

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C U V : Type*} [CommRing C] [Bialgebra ℂ C]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

/-- Multiplication of a functional by a coefficient, defined by `(af)(b) = f(ab)`. -/
def multiplyCoefficient (f : C⋆) : C →ₗ[ℂ] C⋆ where
  toFun a := toConv (f.ofConv.comp (LinearMap.mul ℂ C a))
  map_add' a b := by rw [map_add, LinearMap.comp_add, toConv_add]
  map_smul' c a := by rw [map_smul, LinearMap.comp_smul, toConv_smul]; rfl

@[simp] theorem multiplyCoefficient_apply (f : C⋆) (a b : C) :
    (multiplyCoefficient f a) b = f (a * b) := rfl

/-- Contraction of a tensor by the coefficient multiple of a functional. -/
def contractCoefficient (f : C⋆) (z : V ⊗[ℂ] C) : C →ₗ[ℂ] V :=
  (LinearMap.applyₗ (R := ℂ) z).comp
    (LinearMap.tensorComponent.comp ((WithConv.linearEquiv ℂ _).toLinearMap.comp (multiplyCoefficient f)))

/-- Contracting the scalar extension of an action multiplies the compact functional by the coefficient. -/
theorem contract_action (ρ : U →ₗ[ℂ] Module.End ℂ V)
    (f : C⋆) (t : U ⊗[ℂ] C) (z : V ⊗[ℂ] C) :
    LinearMap.tensorComponent f.ofConv ((TensorProduct.lift ρ).rTensor C (tensorCombine (t ⊗ₜ[ℂ] z))) =
      TensorProduct.lift ρ (TensorProduct.map LinearMap.id (contractCoefficient f z) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [TensorProduct.add_tmul, map_add, ht, hu]
  | tmul u a =>
    change LinearMap.tensorComponent f.ofConv
        ((TensorProduct.lift ρ).rTensor C (tensorCombine ((u ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] z))) =
      ρ u (LinearMap.tensorComponent (multiplyCoefficient f a).ofConv z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [TensorProduct.tmul_add, map_add, hz, hw]
    | tmul v b =>
      simp only [tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, LinearMap.tensorComponent_tmul,
        TensorProduct.lift.tmul, map_smul]
      rfl

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g}

/-- Contraction with the adjoint coaction gives the change of order between
a convolution functional and an enveloping-algebra operator. -/
theorem envelopingAction_cross (cV : TauCeti.Comodule ℂ C V)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hσ : P.Equations cV σ) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (f : C⋆) (u : UniversalEnvelopingAlgebra ℂ g) (v : V) :
    letI := cV
    let ρ := (UniversalEnvelopingAlgebra.lift ℂ σ).toLinearMap
    comoduleAction V f (ρ u v) = TensorProduct.lift ρ
      (TensorProduct.map LinearMap.id (contractCoefficient f (cV.coact v))
        ((EnvelopingCoaction.comodule P.adjoint hP).coact u)) := by
  let _ := cV
  let _ := P.adjoint
  let _ := tensor ℂ C g V
  let E := EnvelopingCoaction.comodule P.adjoint hP
  let _ : TauCeti.Comodule ℂ C (UniversalEnvelopingAlgebra ℂ g) := E
  let ρ := (UniversalEnvelopingAlgebra.lift ℂ σ).toLinearMap
  let _ := tensor ℂ C (UniversalEnvelopingAlgebra ℂ g) V
  have h (x : g) (w : V) :
      cV.coact (σ x w) =
        (TensorProduct.lift σ.toLinearMap).rTensor C
          (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] cV.coact w)) := by
    obtain ⟨F, hF⟩ := hσ.2
    have e := (F.map_coact_apply (x ⊗ₜ[ℂ] w)).symm
    change cV.coact (F.toLinearMap (x ⊗ₜ[ℂ] w)) =
      F.toLinearMap.rTensor C ((tensor ℂ C g V).coact (x ⊗ₜ[ℂ] w)) at e
    rw [hF, tensor_coact, tensorCoact_tmul] at e
    exact e
  have h' := LinearMap.congr_fun (EnvelopingCoaction.action_rational P.adjoint hP cV σ h)
    (u ⊗ₜ[ℂ] v)
  have e :
      cV.coact (ρ u v) = (TensorProduct.lift ρ).rTensor C
        (tensorCombine (E.coact u ⊗ₜ[ℂ] cV.coact v)) := by
    change (TensorProduct.lift ρ).rTensor C
        ((tensor ℂ C (UniversalEnvelopingAlgebra ℂ g) V).coact (u ⊗ₜ[ℂ] v)) =
      cV.coact (ρ u v) at h'
    rw [tensor_coact, tensorCoact_tmul] at h'
    exact h'.symm
  change LinearMap.tensorComponent f.ofConv (cV.coact (ρ u v)) = _
  rw [e]
  exact contract_action ρ f (E.coact u) (cV.coact v)

/-- The pairing condition identifies the infinitesimal compact action
with the convolution operator of the corresponding tangent functional. -/
theorem tangentAction_eq (cV : TauCeti.Comodule ℂ C V)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (hσ : P.Equations cV σ) (D : AlgebraicGroupLieAlgebra ℂ C) :
    letI := cV
    comoduleAction V (toConv (tangentFunctional C D)) = σ (P.inclusion D) :=
  (hσ.1 D).symm

end ClassicalFPP.CompactHecke
