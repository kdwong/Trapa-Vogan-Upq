import ClassicalFPP.CompactCoinvariantTensorCoherence

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] (hC : AlgebraicPointsSeparate C)
  (T U : Representations.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local notation "Tᵛ" => finiteDualModule hC T
local notation "Uᵛ" => finiteDualModule hC U
local notation "TU" => tensorProduct T U hC
local notation "UTᵛ" => tensorProduct (Uᵛ) (Tᵛ) hC
local instance tensorFactorsFinite : FiniteDimensional ℂ (TU).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local notation "TUᵛ" => finiteDualModule hC (TU)

private def dualFactorLinearEquiv : (UTᵛ).V ≃ₗ[ℂ] Module.Dual ℂ (TU).V :=
  TensorProduct.comm ℂ (Module.Dual ℂ U.V) (Module.Dual ℂ T.V) ≪≫ₗ
    TensorProduct.dualDistribEquiv ℂ T.V U.V

private theorem dualFactorLinearEquiv_tmul
    (ψ : Module.Dual ℂ U.V) (φ : Module.Dual ℂ T.V) (t : T.V) (u : U.V) :
    dualFactorLinearEquiv hC T U (ψ ⊗ₜ[ℂ] φ) (t ⊗ₜ[ℂ] u) = φ t * ψ u :=
  TensorProduct.dualDistrib_apply φ ψ t u

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The contragredient of a tensor product is the tensor product of
the contragredients in reversed order. -/
def tensorDualFactorIso : (UTᵛ) ≅ (TUᵛ) := by
  let L := dualFactorLinearEquiv hC T U
  refine isoOfLinearEquiv (X := UTᵛ) (Y := TUᵛ) L ⟨?_, ?_⟩
  · intro x z
    have h : L.toLinearMap.comp ((UTᵛ).action x) = ((TUᵛ).action x).comp L.toLinearMap := by
      apply TensorProduct.ext'
      intro ψ φ
      apply TensorProduct.ext'
      intro t u
      have ht := tensorProduct_action_tmul T U hC x t u
      let ψ' : Module.Dual ℂ U.V := (Uᵛ).action x ψ
      let φ' : Module.Dual ℂ T.V := (Tᵛ).action x φ
      change L ((UTᵛ).action x (ψ ⊗ₜ[ℂ] φ)) (t ⊗ₜ[ℂ] u) =
        (show Module.Dual ℂ (TU).V from (TUᵛ).action x (L (ψ ⊗ₜ[ℂ] φ))) (t ⊗ₜ[ℂ] u)
      rw [tensorProduct_action_tmul, finiteDualModule_action_apply, ht]
      simp only [map_add, LinearMap.add_apply]
      change L (ψ' ⊗ₜ[ℂ] φ) (t ⊗ₜ[ℂ] u) + L (ψ ⊗ₜ[ℂ] φ') (t ⊗ₜ[ℂ] u) =
        -(L (ψ ⊗ₜ[ℂ] φ) ((T.action x t) ⊗ₜ[ℂ] u) +
          L (ψ ⊗ₜ[ℂ] φ) (t ⊗ₜ[ℂ] (U.action x u)))
      have hψ : ψ' u = -(show Module.Dual ℂ U.V from ψ) (U.action x u) := finiteDualModule_action_apply hC U x ψ u
      have hφ : φ' t = -(show Module.Dual ℂ T.V from φ) (T.action x t) := finiteDualModule_action_apply hC T x φ t
      erw [dualFactorLinearEquiv_tmul hC T U ψ' φ t u,
        dualFactorLinearEquiv_tmul hC T U ψ φ' t u,
        dualFactorLinearEquiv_tmul hC T U ψ φ (T.action x t) u,
        dualFactorLinearEquiv_tmul hC T U ψ φ t (U.action x u), hψ, hφ]
      ring
    exact LinearMap.congr_fun h z
  · symm
    apply colinear_of_algebraicPoints hC
    intro p z
    let q : WithConv (C →ₐ[ℂ] ℂ) := toConv p
    have h : L.toLinearMap.comp (atPoint p (UTᵛ).coaction) =
        (atPoint p (TUᵛ).coaction).comp L.toLinearMap := by
      apply TensorProduct.ext'
      intro ψ φ
      apply TensorProduct.ext'
      intro t u
      change L (atPoint q.ofConv (UTᵛ).coaction (ψ ⊗ₜ[ℂ] φ)) (t ⊗ₜ[ℂ] u) =
        (show Module.Dual ℂ (TU).V from atPoint q.ofConv (TUᵛ).coaction (L (ψ ⊗ₜ[ℂ] φ))) (t ⊗ₜ[ℂ] u)
      rw [show atPoint q.ofConv (UTᵛ).coaction (ψ ⊗ₜ[ℂ] φ) =
        atPoint q.ofConv (Uᵛ).coaction ψ ⊗ₜ[ℂ] atPoint q.ofConv (Tᵛ).coaction φ from
        tensorProduct_atPoint hC (Uᵛ) (Tᵛ) q.ofConv ψ φ]
      rw [finiteDualModule_atPoint hC (TU) q,
        show atPoint (q⁻¹).ofConv (TU).coaction (t ⊗ₜ[ℂ] u) =
          atPoint (q⁻¹).ofConv T.coaction t ⊗ₜ[ℂ] atPoint (q⁻¹).ofConv U.coaction u from
          tensorProduct_atPoint hC T U (q⁻¹).ofConv t u]
      let ψ' : Module.Dual ℂ U.V := atPoint q.ofConv (Uᵛ).coaction ψ
      let φ' : Module.Dual ℂ T.V := atPoint q.ofConv (Tᵛ).coaction φ
      let t' := atPoint (q⁻¹).ofConv T.coaction t
      let u' := atPoint (q⁻¹).ofConv U.coaction u
      change L (ψ' ⊗ₜ[ℂ] φ') (t ⊗ₜ[ℂ] u) = L (ψ ⊗ₜ[ℂ] φ) (t' ⊗ₜ[ℂ] u')
      have hψ : ψ' u = (show Module.Dual ℂ U.V from ψ) u' := finiteDualModule_atPoint hC U q ψ u
      have hφ : φ' t = (show Module.Dual ℂ T.V from φ) t' := finiteDualModule_atPoint hC T q φ t
      exact (dualFactorLinearEquiv_tmul hC T U ψ' φ' t u).trans
        ((congrArg₂ (· * ·) hφ hψ).trans (dualFactorLinearEquiv_tmul hC T U ψ φ t' u').symm)
    exact LinearMap.congr_fun h z

/-- Evaluation of the contragredient of a tensor product on pure tensors. -/
theorem tensorDualFactorIso_tmul
    (ψ : Module.Dual ℂ U.V) (φ : Module.Dual ℂ T.V) (t : T.V) (u : U.V) :
    (show Module.Dual ℂ (TU).V from linearMap (tensorDualFactorIso hC T U).hom (ψ ⊗ₜ[ℂ] φ)) (t ⊗ₜ[ℂ] u) = φ t * ψ u :=
  dualFactorLinearEquiv_tmul hC T U ψ φ t u

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of two tensor right adjoints is reassociation
followed by the contragredient tensor comparison. -/
theorem tensorDualCompIso_hom :
    (tensorDualCompIso hC T U).hom =
      (tensorRightAssocIso hC (Uᵛ) (Tᵛ)).hom ≫
        (tensorRightFactorIso hC (tensorDualFactorIso hC T U)).hom := by
  apply NatTrans.ext
  funext V
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro v ψ φ
  apply (tensorDualEval hC (TU) V).injective
  apply TensorProduct.ext'
  intro t u
  refine (tensorDualCompIso_eval hC T U V ((v ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ) t u).trans ?_
  let a := tensorRightAssocIso hC (Uᵛ) (Tᵛ)
  let q := (tensorDualFactorIso hC T U).hom
  let b := tensorRightFactorIso hC (tensorDualFactorIso hC T U)
  have h : linearMap ((a.hom ≫ b.hom).app V) ((v ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ) =
      v ⊗ₜ[ℂ] linearMap q (ψ ⊗ₜ[ℂ] φ) := by
    change linearMap (tensorRightFactorMap hC V q)
      (linearMap (tensorAssocIso hC V (Uᵛ) (Tᵛ)).hom ((v ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ)) = _
    rw [tensorAssocIso_hom_tmul]
    exact LinearMap.lTensor_tmul _ _ _ _
  have h' := congrArg (fun z : (tensorProduct V (TUᵛ) hC).V ↦
    tensorDualEval hC (TU) V z (t ⊗ₜ[ℂ] u)) h
  refine Eq.trans ?_ h'.symm
  change tensorDualEval hC U V
      (tensorDualEval hC T (tensorProduct V (Uᵛ) hC) ((v ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] φ) t) u =
    tensorDualEval hC (TU) V
      (v ⊗ₜ[ℂ] linearMap (tensorDualFactorIso hC T U).hom (ψ ⊗ₜ[ℂ] φ)) (t ⊗ₜ[ℂ] u)
  rw [tensorDualEval_tmul, tensorDualEval_tmul, tensorDualFactorIso_tmul]
  change ((LinearMap.applyₗ (R := ℂ) u).comp (tensorDualEval hC U V).toLinearMap)
    ((show Module.Dual ℂ T.V from φ) t • (v ⊗ₜ[ℂ] ψ)) = _
  rw [map_smul]
  change (show Module.Dual ℂ T.V from φ) t • tensorDualEval hC U V (v ⊗ₜ[ℂ] ψ) u = _
  rw [tensorDualEval_tmul, smul_smul]

end ClassicalFPP.Representations
