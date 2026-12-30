import ClassicalFPP.CompactHeckeComodule
import ClassicalFPP.CompactHeckeCoefficients

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C ι : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule)) (i₀ : ι)

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
private abbrev trivialUnit : C⋆ := localUnit D hD ({i₀} : Finset ι)
local notation "λ₀" => trivialUnit D hD i₀

/-- A left integral in the convolution algebra of the coordinate Hopf algebra. -/
def IsLeftIntegral (f : C⋆) : Prop := ∀ g : C⋆, g * f = g (1 : C) • f

/-- A right integral in the convolution algebra of the coordinate Hopf algebra. -/
def IsRightIntegral (f : C⋆) : Prop := ∀ g : C⋆, f * g = g (1 : C) • f

variable (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

include h₀ in
theorem integralAtTrivial_one : λ₀ (1 : C) = 1 := by
  have h : (1 : C) ∈ D i₀ := show (1 : C) ∈ (D i₀).toSubmodule from
    h₀ ▸ Submodule.mem_span_singleton_self (1 : C)
  rw [localUnit_apply D hD {i₀} i₀ 1 h, if_pos (Finset.mem_singleton_self i₀)]
  exact (Bialgebra.counitAlgHom ℂ C).map_one

private theorem integral_supported : SupportedOn D {i₀} λ₀ := fun i hi x hx ↦ by
  rw [localUnit_apply D hD {i₀} i x hx, if_neg hi]

include h₀ in
/-- The counit on the trivial summand, extended by zero, is a right integral. -/
theorem integralAtTrivial_right : IsRightIntegral λ₀ := by
  intro f
  apply ext_on_summands D hD
  intro i x hx
  by_cases hi : i = i₀
  · subst i
    have hx' : x ∈ ℂ ∙ (1 : C) := h₀ ▸ hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx'
    change (λ₀ * f).ofConv (a • (1 : C)) = (f (1 : C) • λ₀).ofConv (a • (1 : C))
    rw [map_smul, map_smul]
    congr 1
    change (λ₀ * f) (1 : C) = f (1 : C) * λ₀ (1 : C)
    rw [LinearMap.convMul_apply, show Coalgebra.comul (R := ℂ) (1 : C) = (1 : C) ⊗ₜ[ℂ] (1 : C)
      from (Bialgebra.comulAlgHom ℂ C).map_one, TensorProduct.map_tmul, LinearMap.mul'_apply]
    exact mul_comm _ _
  · have h : i ∉ ({i₀} : Finset ι) := fun hm ↦ hi (Finset.mem_singleton.mp hm)
    calc
      _ = 0 := (integral_supported D hD i₀).mul_right D f i h x hx
      _ = _ := by
        change 0 = f (1 : C) • λ₀ x
        rw [integral_supported D hD i₀ i h x hx, smul_zero]

include h₀ in
/-- The integral on the trivial summand is also a left integral. -/
theorem integralAtTrivial_left : IsLeftIntegral λ₀ := fun f ↦
  (localUnit_comm D hD {i₀} f).symm.trans (integralAtTrivial_right D hD i₀ h₀ f)

include h₀ in
/-- Every left integral is a scalar multiple of the normalized one. -/
theorem leftIntegral_eq (f : C⋆) (hf : IsLeftIntegral f) : f = f (1 : C) • λ₀ := by
  have h := hf λ₀
  rw [integralAtTrivial_one D hD i₀ h₀, one_smul] at h
  exact h.symm.trans (integralAtTrivial_right D hD i₀ h₀ f)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ C V]

/-- Averaging by the normalized integral, expressed using the rational coaction. -/
def averageAtTrivial : Module.End ℂ V := comoduleAction V λ₀

local notation "E" => averageAtTrivial (V := V) D hD i₀

include h₀ in
theorem coact_averageAtTrivial (v : V) : coact (C := C) (E v) = E v ⊗ₜ[ℂ] (1 : C) := by
  apply tensor_eq_of_components
  intro f
  change comoduleAction V (toConv f) (comoduleAction V λ₀ v) = _
  rw [← Module.End.mul_apply, ← map_mul,
    integralAtTrivial_left D hD i₀ h₀ (toConv f), map_smul, LinearMap.smul_apply,
    LinearMap.tensorComponent_tmul]
  rfl

include h₀ in
theorem averageAtTrivial_of_invariant (v : V) (hv : coact (C := C) v = v ⊗ₜ[ℂ] (1 : C)) :
    E v = v := by
  change LinearMap.tensorComponent (λ₀).ofConv (coact (C := C) v) = v
  rw [hv, LinearMap.tensorComponent_tmul, integralAtTrivial_one D hD i₀ h₀, one_smul]

include h₀ in
theorem averageAtTrivial_idempotent (v : V) : E (E v) = E v :=
  averageAtTrivial_of_invariant D hD i₀ h₀ (E v) (coact_averageAtTrivial D hD i₀ h₀ v)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ C W]

/-- Algebraic averaging commutes with every comodule homomorphism. -/
theorem map_averageAtTrivial (F : Hom ℂ C V W) (v : V) :
    F.toLinearMap (E v) = averageAtTrivial (V := W) D hD i₀ (F.toLinearMap v) := by
  change F.toLinearMap (LinearMap.tensorComponent (λ₀).ofConv (coact (C := C) v)) =
    LinearMap.tensorComponent (λ₀).ofConv (coact (C := C) (F.toLinearMap v))
  have h : coact (C := C) (F.toLinearMap v) =
      TensorProduct.map F.toLinearMap LinearMap.id (coact (C := C) v) := (F.map_coact_apply v).symm
  rw [h, LinearMap.tensorComponent_map, LinearMap.comp_id]

include hD h₀ in
/-- Taking rational compact invariants preserves surjections. -/
theorem exists_invariant_preimage (F : Hom ℂ C V W) (hF : Function.Surjective F.toLinearMap)
    (w : W) (hw : coact (C := C) w = w ⊗ₜ[ℂ] (1 : C)) :
    ∃ v : V, coact (C := C) v = v ⊗ₜ[ℂ] (1 : C) ∧ F.toLinearMap v = w := by
  obtain ⟨v, rfl⟩ := hF w
  refine ⟨E v, coact_averageAtTrivial D hD i₀ h₀ v, ?_⟩
  rw [map_averageAtTrivial, averageAtTrivial_of_invariant D hD i₀ h₀ _ hw]


end ClassicalFPP.CompactHecke

