import ClassicalFPP.AbsoluteCochainDuality
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

local instance topCycleExteriorChainsAddCommGroup {E : Type*} [AddCommGroup E] [Module ℂ E] (n : ℕ) :
    AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

/-- The coefficient vectors annihilated by every prescribed Lie action. -/
abbrev actionInvariantSubmodule : Submodule ℂ U := ⨅ x, LinearMap.ker (ρ x)

@[simp] theorem mem_actionInvariantSubmodule (u : U) :
    u ∈ actionInvariantSubmodule ρ ↔ ∀ x, ρ x u = 0 := by
  simp only [actionInvariantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The coefficient inclusion on exterior chains. -/
abbrev invariantChainInclusion (n : ℕ) :
    Chains W (actionInvariantSubmodule ρ) n →ₗ[ℂ] Chains W U n :=
  (actionInvariantSubmodule ρ).subtype.lTensor (⋀[ℂ]^n W)

/-- A degree-zero cochain is closed precisely when its value is annihilated by the action. -/
theorem differential_zero_eq_zero_iff (f : Cochain W U 0) :
    differential ρ b 0 f = 0 ↔ ∀ x, ρ x (f 0) = 0 := by
  have hc (v : Fin 0 → W) : f v = f 0 := congrArg f (Subsingleton.elim _ _)
  have hv (v : Fin 1 → W) : differential ρ b 0 f v = ρ (v 0) (f 0) := by
    simp [differential, actionDifferential_apply, hc]
  constructor
  · intro h x
    have hh := AlternatingMap.congr_fun h (fun _ : Fin 1 ↦ x)
    simpa only [hv, AlternatingMap.zero_apply] using hh
  · intro h
    apply AlternatingMap.ext
    intro v
    rw [hv, h, AlternatingMap.zero_apply]

/-- Evaluating a top chain by a volume form gives the constant degree-zero cochain. -/
theorem volumeChainMap_top_apply (Ω : ExteriorAlgebra ℂ W →ₗ[ℂ] ℂ) (n : ℕ)
    (ξ : ⋀[ℂ]^n W) (u : U) (v : Fin 0 → W) :
    volumeChainMap Ω n 0 (ξ ⊗ₜ[ℂ] u) v = Ω ξ • u := by
  rw [volumeChainMap_tmul, volumeCochain_apply]
  change Ω ((ξ : ExteriorAlgebra ℂ W) * ExteriorAlgebra.ιMulti ℂ 0 v) • u = _
  rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one]

variable [FiniteDimensional ℂ W]
  (hsk : ∀ x y, b y x = -b x y)
  (htrace : ∀ x, LinearMap.trace ℂ W (b x) = 0)

include hsk htrace in
/-- Under a nonzero volume form, a top chain is a cycle precisely when
its degree-zero image is annihilated by the coefficient action. -/
theorem boundary_top_eq_zero_iff {n : ℕ} (hm : Module.finrank ℂ W = n + 1)
    (Ω : ExteriorAlgebra ℂ W →ₗ[ℂ] ℂ)
    (hΩ : Ω.comp (⋀[ℂ]^(n + 1) W).subtype ≠ 0) (z : Chains W U (n + 1)) :
    boundary ρ b n z = 0 ↔ ∀ x, ρ x ((volumeChainMap Ω (n + 1) 0 z) 0) = 0 := by
  have ht : determinantCoefficientAction (E := U) b = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro u
    change LinearMap.trace ℂ W (b x) • u = 0
    rw [htrace, zero_smul]
  have hs : ρ - determinantCoefficientAction (E := U) b = ρ := by rw [ht, sub_zero]
  have h := volumeChainMap_boundary Ω ρ b hsk (j := n) (k := 0) (by omega) z
  rw [hs] at h
  have hinj := (volumeChainMap_bijective (V := U) Ω (j := n) (k := 1) hm hΩ).injective
  have hsign : (-1 : ℂ)^(n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro hz
    have he : (-1 : ℂ)^(n + 1) • differential ρ b 0 (volumeChainMap Ω (n + 1) 0 z) = 0 := by
      exact h.symm.trans (by rw [hz, map_zero])
    have hd := (smul_eq_zero.mp he).resolve_left hsign
    exact (differential_zero_eq_zero_iff ρ b _).mp hd
  · intro hz
    have hd := (differential_zero_eq_zero_iff ρ b _).mpr hz
    apply hinj
    exact h.trans (by rw [hd, smul_zero, map_zero])


/-- Tensoring the invariant coefficient inclusion is injective. -/
theorem invariantChainInclusion_injective (n : ℕ) :
    Function.Injective (invariantChainInclusion ρ n) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    (actionInvariantSubmodule ρ).subtype Subtype.val_injective

include hsk htrace in
/-- Top cycles are precisely exterior top chains with invariant coefficients.
The inclusion is canonical and does not depend on a choice of volume. -/
theorem boundary_top_ker_eq_range {n : ℕ} (hm : Module.finrank ℂ W = n + 1) :
    LinearMap.ker (boundary ρ b n) = LinearMap.range (invariantChainInclusion ρ (n + 1)) := by
  let D := ⋀[ℂ]^(n + 1) W
  letI : FiniteDimensional ℂ D :=
    Module.Finite.of_basis ((Module.finBasis ℂ W).exteriorPower (n + 1))
  have hdim : Module.finrank ℂ D = Module.finrank ℂ ℂ := by
    simp only [D, exteriorPower.finrank_eq, hm, Nat.choose_self, Module.finrank_self]
  obtain ⟨e⟩ : Nonempty (D ≃ₗ[ℂ] ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  let ξ := e.symm 1
  let Ω : ExteriorAlgebra ℂ W →ₗ[ℂ] ℂ := e.toLinearMap.comp D.subtype.leftInverse
  have hΩeval (v : D) : Ω v = e v :=
    congrArg e (LinearMap.leftInverse_apply_of_inj D.ker_subtype v)
  have hξ : Ω ξ = 1 := (hΩeval ξ).trans (e.apply_symm_apply 1)
  have hΩ : Ω.comp D.subtype ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h ξ
    change Ω ξ = 0 at he
    exact one_ne_zero (hξ.symm.trans he)
  have hinj := (volumeChainMap_bijective (V := U) Ω (j := n + 1) (k := 0) (by omega) hΩ).injective
  apply le_antisymm
  · intro z hz
    have hv := (boundary_top_eq_zero_iff ρ b hsk htrace hm Ω hΩ z).mp hz
    let v : actionInvariantSubmodule ρ :=
      ⟨(volumeChainMap Ω (n + 1) 0 z) 0, (mem_actionInvariantSubmodule ρ _).mpr hv⟩
    refine ⟨ξ ⊗ₜ[ℂ] v, ?_⟩
    apply hinj
    apply AlternatingMap.ext
    intro w
    change volumeChainMap Ω (n + 1) 0 (ξ ⊗ₜ[ℂ] (v : U)) w = volumeChainMap Ω (n + 1) 0 z w
    rw [volumeChainMap_top_apply, hξ, one_smul]
    exact congrArg (volumeChainMap Ω (n + 1) 0 z) (Subsingleton.elim _ _)
  · rw [LinearMap.range_le_ker_iff]
    apply TensorProduct.ext'
    intro η v
    change boundary ρ b n (η ⊗ₜ[ℂ] (v : U)) = 0
    apply (boundary_top_eq_zero_iff ρ b hsk htrace hm Ω hΩ _).mpr
    intro x
    rw [volumeChainMap_top_apply, map_smul, (mem_actionInvariantSubmodule ρ _).mp v.property x, smul_zero]

include hsk htrace in
/-- The canonical inclusion identifies determinant tensors with the top cycle space. -/
def topCyclesEquiv {n : ℕ} (hm : Module.finrank ℂ W = n + 1) :
    Chains W (actionInvariantSubmodule ρ) (n + 1) ≃ₗ[ℂ] LinearMap.ker (boundary ρ b n) :=
  (LinearEquiv.ofInjective (invariantChainInclusion ρ (n + 1))
    (invariantChainInclusion_injective ρ (n + 1))).trans
      (LinearEquiv.ofEq _ _ (boundary_top_ker_eq_range ρ b hsk htrace hm).symm)

/-- The outgoing exterior boundary, with the zero boundary in degree zero. -/
def topDegreeBoundary (m : ℕ) : Chains W U m →ₗ[ℂ] Chains W U (m - 1) :=
  match m with
  | 0 => 0
  | n + 1 => boundary ρ b n

include hsk htrace in
/-- The canonical description of top cycles includes the zero-dimensional Lie algebra. -/
theorem topDegreeBoundary_ker_eq_range {m : ℕ} (hm : Module.finrank ℂ W = m) :
    LinearMap.ker (topDegreeBoundary ρ b m) = LinearMap.range (invariantChainInclusion ρ m) := by
  cases m with
  | zero =>
    letI : Subsingleton W := (Module.finrank_eq_zero_iff_of_free ℂ W).mp hm
    have hs : Function.Surjective (actionInvariantSubmodule ρ).subtype := by
      intro u
      refine ⟨⟨u, ?_⟩, rfl⟩
      rw [mem_actionInvariantSubmodule]
      intro x
      rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    change LinearMap.ker (0 : Chains W U 0 →ₗ[ℂ] Chains W U 0) = _
    rw [LinearMap.ker_zero]
    exact (LinearMap.range_eq_top.mpr (LinearMap.lTensor_surjective (⋀[ℂ]^0 W) hs)).symm
  | succ n => exact boundary_top_ker_eq_range ρ b hsk htrace hm

include hsk htrace in
/-- The determinant tensor with invariant coefficients is canonically the top cycle space. -/
def topDegreeCyclesEquiv {m : ℕ} (hm : Module.finrank ℂ W = m) :
    Chains W (actionInvariantSubmodule ρ) m ≃ₗ[ℂ] LinearMap.ker (topDegreeBoundary ρ b m) :=
  (LinearEquiv.ofInjective (invariantChainInclusion ρ m)
    (invariantChainInclusion_injective ρ m)).trans
      (LinearEquiv.ofEq _ _ (topDegreeBoundary_ker_eq_range ρ b hsk htrace hm).symm)

@[simp] theorem topDegreeCyclesEquiv_coe {m : ℕ} (hm : Module.finrank ℂ W = m)
    (z : Chains W (actionInvariantSubmodule ρ) m) :
    (topDegreeCyclesEquiv ρ b hsk htrace hm z : Chains W U m) = invariantChainInclusion ρ m z := rfl

end ClassicalFPP.LieCochain
