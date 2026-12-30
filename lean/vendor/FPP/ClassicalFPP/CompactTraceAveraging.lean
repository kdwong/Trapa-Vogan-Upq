import ClassicalFPP.RationalFiniteDual
import ClassicalFPP.RationalTensorMaps
import ClassicalFPP.CompactHeckeIntegral
import Mathlib.LinearAlgebra.Trace

noncomputable section

open TauCeti.Comodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable {C V ι : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ C V) (hC : AlgebraicPointsSeparate C)

private abbrev traceTensorCoaction : TauCeti.Comodule ℂ C (V ⊗[ℂ] Module.Dual ℂ V) :=
  letI := c
  letI := finiteDual c hC
  tensor ℂ C V (Module.Dual ℂ V)

local notation "CT" => traceTensorCoaction c hC
local notation "C₁" => (trivial : TauCeti.Comodule ℂ C ℂ)

/-- Contraction of an endomorphism tensor is rationally invariant. -/
def finiteTensorContractionHom :
    letI := CT
    letI := C₁
    Hom ℂ C (V ⊗[ℂ] Module.Dual ℂ V) ℂ := by
  letI := CT
  letI := C₁
  refine ⟨contractRight ℂ V, ?_⟩
  apply colinear_of_algebraicPoints hC
  intro p w
  have h : (contractRight ℂ V).comp (atPoint p (CT)) =
      (atPoint p (C₁)).comp (contractRight ℂ V) := by
    apply TensorProduct.ext'
    intro v φ
    rw [LinearMap.comp_apply, atPoint_tensor p c (finiteDual c hC), contractRight_apply]
    change atPoint (toConv p).ofConv (finiteDual c hC) φ (atPoint (toConv p).ofConv c v) =
      LinearMap.tensorComponent p.toLinearMap (φ v ⊗ₜ[ℂ] (1 : C))
    rw [finiteDual_atPoint, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
    simp only [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_one, one_smul]
  exact LinearMap.congr_fun h w

variable [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

include h₀ in
/-- The original normalized compact average preserves tensor contraction. -/
theorem contractRight_averageAtTrivial (w : V ⊗[ℂ] Module.Dual ℂ V) :
    letI := CT
    contractRight ℂ V (CompactHecke.averageAtTrivial D hD i₀ w) = contractRight ℂ V w := by
  letI := CT
  letI := C₁
  exact (CompactHecke.map_averageAtTrivial D hD i₀ (finiteTensorContractionHom c hC) w).trans
    (CompactHecke.averageAtTrivial_of_invariant D hD i₀ h₀ _ (by rfl))

include h₀ in
/-- The endomorphism represented by an averaged tensor has the original trace.
No positivity or irreducibility assumption is needed. -/
theorem trace_dualTensorHom_averageAtTrivial (w : V ⊗[ℂ] Module.Dual ℂ V) :
    letI := CT
    LinearMap.trace ℂ V
        (dualTensorHom ℂ V V ((TensorProduct.comm ℂ V (Module.Dual ℂ V))
          (CompactHecke.averageAtTrivial D hD i₀ w))) = contractRight ℂ V w := by
  letI := CT
  rw [LinearMap.trace_eq_contract_apply]
  have hc : (contractLeft ℂ V).comp
      (TensorProduct.comm ℂ V (Module.Dual ℂ V)).toLinearMap = contractRight ℂ V := by
    apply TensorProduct.ext'
    intro v φ
    rfl
  exact (LinearMap.congr_fun hc (CompactHecke.averageAtTrivial D hD i₀ w)).trans
    (contractRight_averageAtTrivial c hC D hD i₀ h₀ w)

end ClassicalFPP.RationalComodule

