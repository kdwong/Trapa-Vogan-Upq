import ClassicalFPP.CompactHeckeIntegral
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section

open WithConv TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.CompactHecke

variable {C : Type*} [CommRing C] [HopfAlgebra ℂ C]
  {V W E : Type*} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ C V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ C W] [AddCommGroup E] [Module ℂ E]

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

variable (C V) in
/-- The linear span of differences between the convolution action and its trivial character. -/
def coinvariantRelations : Submodule ℂ V :=
  ⨆ f : C⋆, LinearMap.range (comoduleAction V f - f (1 : C) • LinearMap.id)

abbrev RationalCoinvariants := V ⧸ coinvariantRelations C V

variable (C V) in
/-- The subspace of vectors with trivial coaction. -/
def invariantVectors : Submodule ℂ V :=
  LinearMap.ker (coact - (TensorProduct.mk ℂ V C).flip (1 : C))

@[simp] theorem mem_invariantVectors_iff (v : V) :
    v ∈ invariantVectors C V ↔ coact (C := C) v = v ⊗ₜ[ℂ] (1 : C) := by
  rw [invariantVectors, LinearMap.mem_ker, LinearMap.sub_apply]
  exact sub_eq_zero

theorem coinvariantRelations_le_ker_iff (F : V →ₗ[ℂ] E) :
    coinvariantRelations C V ≤ LinearMap.ker F ↔
      ∀ (f : C⋆) (v : V), F (comoduleAction V f v) = f (1 : C) • F v := by
  rw [coinvariantRelations, iSup_le_iff]
  apply forall_congr'
  intro f
  rw [LinearMap.range_le_ker_iff, LinearMap.ext_iff]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.zero_apply, map_sub, map_smul, sub_eq_zero]

/-- A map factors through rational coinvariants precisely when it intertwines with the trivial coaction. -/
theorem coinvariantRelations_le_ker_iff_coact (F : V →ₗ[ℂ] E) :
    coinvariantRelations C V ≤ LinearMap.ker F ↔
      ∀ v, F.rTensor C (coact (C := C) v) = F v ⊗ₜ[ℂ] (1 : C) := by
  rw [coinvariantRelations_le_ker_iff]
  have h (f : C →ₗ[ℂ] ℂ) (v : V) :
      LinearMap.tensorComponent f (F.rTensor C (coact (C := C) v)) =
        F (comoduleAction V (toConv f) v) := by
    change LinearMap.tensorComponent f (TensorProduct.map F LinearMap.id (coact (C := C) v)) = _
    rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
    rfl
  constructor
  · intro hF v
    apply tensor_eq_of_components
    intro f
    rw [h, LinearMap.tensorComponent_tmul]
    exact hF (toConv f) v
  · intro hF f v
    have e := congrArg (LinearMap.tensorComponent f.ofConv) (hF v)
    rwa [h, LinearMap.tensorComponent_tmul, toConv_ofConv] at e

variable {ι : Type*} [DecidableEq ι] (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule)) (i₀ : ι)
  (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

private abbrev trivialFunctional : C⋆ := localUnit D hD ({i₀} : Finset ι)
local notation "λ₀" => trivialFunctional D hD i₀
local notation "A" => averageAtTrivial (V := V) D hD i₀

include h₀ in
theorem coinvariantRelations_eq_ker_average :
    coinvariantRelations C V = LinearMap.ker A := by
  apply le_antisymm
  · apply (coinvariantRelations_le_ker_iff (C := C) A).mpr
    intro f v
    let T := comoduleAction (C := C) V
    have e : T (λ₀ * f) = f (1 : C) • T λ₀ := by
      rw [integralAtTrivial_right D hD i₀ h₀ f]
      exact T.toLinearMap.map_smul (f (1 : C)) λ₀
    have e' := (T.map_mul λ₀ f).symm.trans e
    unfold averageAtTrivial
    exact LinearMap.congr_fun e' v
  · intro v hv
    have e : A v = 0 := LinearMap.mem_ker.mp hv
    have hr : -v ∈ coinvariantRelations C V := by
      apply le_iSup (fun f : C⋆ ↦ LinearMap.range
        (comoduleAction V f - f (1 : C) • LinearMap.id)) λ₀
      refine ⟨v, ?_⟩
      change A v - λ₀ (1 : C) • v = -v
      rw [e, integralAtTrivial_one D hD i₀ h₀, one_smul, zero_sub]
    simpa only [neg_neg] using (coinvariantRelations C V).neg_mem hr

/-- Averaging identifies the rational coinvariant quotient with the invariants. -/
def coinvariantsEquivInvariants : RationalCoinvariants (C := C) (V := V) ≃ₗ[ℂ]
    invariantVectors C V := by
  let f := (A).codRestrict (invariantVectors C V)
    (fun v ↦ (mem_invariantVectors_iff (C := C) (A v)).mpr (coact_averageAtTrivial D hD i₀ h₀ v))
  have he : coinvariantRelations C V = LinearMap.ker f := by
    rw [LinearMap.ker_codRestrict]
    exact coinvariantRelations_eq_ker_average D hD i₀ h₀
  refine LinearEquiv.ofBijective ((coinvariantRelations C V).liftQ f he.le) ⟨?_, ?_⟩
  · exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ he)
  · intro v
    refine ⟨(coinvariantRelations C V).mkQ v, Subtype.ext ?_⟩
    exact averageAtTrivial_of_invariant D hD i₀ h₀ (v : V) ((mem_invariantVectors_iff (C := C) (v : V)).mp v.property)

@[simp] theorem coinvariantsEquivInvariants_mkQ (v : V) :
    (coinvariantsEquivInvariants D hD i₀ h₀ ((coinvariantRelations C V).mkQ v) : V) = A v := rfl

/-- A comodule homomorphism induces a map on rational coinvariants. -/
def coinvariantMap (F : Hom ℂ C V W) :
    RationalCoinvariants (C := C) (V := V) →ₗ[ℂ] RationalCoinvariants (C := C) (V := W) :=
  (coinvariantRelations C V).mapQ (coinvariantRelations C W) F.toLinearMap (by
    rw [← Submodule.ker_mkQ (coinvariantRelations C W), ← LinearMap.ker_comp]
    apply (coinvariantRelations_le_ker_iff_coact _).mpr
    intro v
    have h := (coinvariantRelations_le_ker_iff_coact (coinvariantRelations C W).mkQ).mp
      (Submodule.ker_mkQ _).ge (F.toLinearMap v)
    rw [LinearMap.rTensor_comp_apply]
    change (coinvariantRelations C W).mkQ.rTensor C
      (TensorProduct.map F.toLinearMap LinearMap.id (coact (C := C) v)) = _
    rw [F.map_coact_apply]
    exact h)

@[simp] theorem coinvariantMap_mkQ (F : Hom ℂ C V W) (v : V) :
    coinvariantMap F ((coinvariantRelations C V).mkQ v) =
      (coinvariantRelations C W).mkQ (F.toLinearMap v) := rfl

theorem coinvariantsEquivInvariants_natural (F : Hom ℂ C V W)
    (x : RationalCoinvariants (C := C) (V := V)) :
    (coinvariantsEquivInvariants D hD i₀ h₀ (coinvariantMap F x) : W) =
      F.toLinearMap (coinvariantsEquivInvariants D hD i₀ h₀ x : V) := by
  obtain ⟨v, rfl⟩ := (coinvariantRelations C V).mkQ_surjective x
  rw [coinvariantMap_mkQ, coinvariantsEquivInvariants_mkQ, coinvariantsEquivInvariants_mkQ,
    map_averageAtTrivial]

end ClassicalFPP.CompactHecke
