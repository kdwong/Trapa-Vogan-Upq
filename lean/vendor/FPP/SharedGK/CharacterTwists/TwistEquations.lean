import SharedGK.Modules.Basic
import ClassicalFPP.RationalTwist

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.GKCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing
universe v

variable {B g : Type*} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (γ : TauCeti.Comodule ℂ B V) (hσ : P.Equations γ σ)
  (c : GroupLike ℂ B)
  (a : g →ₗ⁅ℂ⁆ Module.End ℂ V) (t : g →ₗ[ℂ] ℂ)
  (ha : ∀ x v, a x v = σ x v + t x • v)
  (ht : ∀ x, t.rTensor B (P.adjoint.coact x) = t x ⊗ₜ[ℂ] (1 : B))

include hσ t ha ht in
private theorem twist_covariance :
    letI := P.adjoint
    letI := γ
    letI := RationalComodule.twist (V := V) c
    letI := tensor ℂ B g V
    ∃ f : Hom ℂ B (g ⊗[ℂ] V) V, f.toLinearMap = TensorProduct.lift a.toLinearMap := by
  let _ := P.adjoint
  let _ := γ
  let δ := γ.coact
  let δ' := (RationalComodule.twist (V := V) c).coact
  let s := RationalComodule.shift V (c : B)
  let A := TensorProduct.lift a.toLinearMap
  let R := TensorProduct.lift σ.toLinearMap
  let F := (TensorProduct.lid ℂ V).toLinearMap
  let L := TensorProduct.map t (LinearMap.id : V →ₗ[ℂ] V)
  have hA : A = R + F.comp L := by
    apply TensorProduct.ext'
    intro x v
    exact ha x v
  have hF (x : g ⊗[ℂ] B) (y : V ⊗[ℂ] B) :
      (F.comp L).rTensor B (tensorCombine (x ⊗ₜ[ℂ] y)) =
        F.rTensor B (tensorCombine (t.rTensor B x ⊗ₜ[ℂ] y)) := by
    rw [LinearMap.rTensor_comp_apply]
    apply congrArg (F.rTensor B)
    have e := LinearMap.congr_fun (tensorCombine_natural (C := B) t
      (LinearMap.id : V →ₗ[ℂ] V)) (x ⊗ₜ[ℂ] y)
    simpa only [L, LinearMap.comp_apply, TensorProduct.map_tmul, ← LinearMap.rTensor_def,
      LinearMap.rTensor_id_apply] using e
  have hcomm (z : (g ⊗[ℂ] V) ⊗[ℂ] B) :
      A.rTensor B (RationalComodule.shift _ (c : B) z) = s (A.rTensor B z) := by
    change TensorProduct.map A LinearMap.id (TensorProduct.map LinearMap.id _ z) =
      TensorProduct.map LinearMap.id _ (TensorProduct.map A LinearMap.id z)
    simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id]
  have hcov (x : g) (v : V) :
      R.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] δ v)) = δ (σ x v) := by
    let _ := tensor ℂ B g V
    obtain ⟨r, hr⟩ := hσ.2
    have e := r.map_coact_apply (x ⊗ₜ[ℂ] v)
    change r.toLinearMap.rTensor B ((tensor ℂ B g V).coact (x ⊗ₜ[ℂ] v)) =
      δ (r.toLinearMap (x ⊗ₜ[ℂ] v)) at e
    rw [hr, tensor_coact, tensorCoact_tmul] at e
    exact e
  let _ := RationalComodule.twist (V := V) c
  let _ := tensor ℂ B g V
  refine ⟨⟨A, ?_⟩, rfl⟩
  apply TensorProduct.ext'
  intro x v
  change A.rTensor B ((tensor ℂ B g V).coact (x ⊗ₜ[ℂ] v)) = δ' (a x v)
  rw [tensor_coact, tensorCoact_tmul]
  change A.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] s (δ v))) = s (δ (a x v))
  rw [RationalComodule.combine_shift, hcomm, hA]
  apply congrArg s
  rw [LinearMap.rTensor_add, LinearMap.add_apply, hcov, hF, ht]
  have hL : F.rTensor B (tensorCombine ((t x ⊗ₜ[ℂ] (1 : B)) ⊗ₜ[ℂ] δ v)) = t x • δ v :=
    tensorCombine_lid (t x) (δ v)
  rw [hL, ha, map_add, map_smul]

include hσ ha ht in
/-- Twisting by a group-like coefficient and adding its differential
preserve the joint equations. -/
theorem twist_equations (hd : ∀ D, t (P.inclusion D) = tangentFunctional B D (c : B)) :
    letI := γ
    P.Equations (RationalComodule.twist c) a := by
  refine ⟨?_, twist_covariance σ γ hσ c a t ha ht⟩
  intro D
  apply LinearMap.ext
  intro v
  rw [ha, hd]
  let _ := γ
  have h := LinearMap.congr_fun (hσ.1 D) v
  change σ (P.inclusion D) v + tangentFunctional B D (c : B) • v =
    LinearMap.tensorComponent (tangentFunctional B D) ((RationalComodule.twist c).coact v)
  rw [RationalComodule.differential_twist, h]

end ClassicalFPP.GKCoordinates
