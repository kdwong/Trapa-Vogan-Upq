import ClassicalFPP.TopLieChainCycles
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (ρ : W →ₗ[ℂ] Module.End ℂ U)

/-- The subspace spanned by the images of the prescribed Lie actions. -/
abbrev actionCoinvariantRelations : Submodule ℂ U := ⨆ x, LinearMap.range (ρ x)

/-- The quotient on which the prescribed Lie action is trivial. -/
abbrev ActionCoinvariants := U ⧸ actionCoinvariantRelations ρ

variable (τ : W →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ U))
  (hτ : ∀ x φ u, τ x φ u = -φ (ρ x u))

include hτ in
/-- Contragredient invariants are precisely the functionals annihilating the action images. -/
theorem dualActionInvariant_eq_annihilator :
    actionInvariantSubmodule τ = (actionCoinvariantRelations ρ).dualAnnihilator := by
  ext φ
  constructor
  · intro hφ
    apply (Submodule.mem_dualAnnihilator φ).mpr
    have h : actionCoinvariantRelations ρ ≤ LinearMap.ker φ := by
      rw [actionCoinvariantRelations, iSup_le_iff]
      intro x
      rintro v ⟨u, rfl⟩
      have he := LinearMap.congr_fun ((mem_actionInvariantSubmodule τ φ).mp hφ x) u
      change τ x φ u = 0 at he
      rw [hτ] at he
      exact neg_eq_zero.mp he
    exact fun v hv ↦ h hv
  · intro hφ
    apply (mem_actionInvariantSubmodule τ φ).mpr
    intro x
    apply LinearMap.ext
    intro u
    rw [hτ]
    have hu : ρ x u ∈ actionCoinvariantRelations ρ :=
      (le_iSup (fun x ↦ LinearMap.range (ρ x)) x) ⟨u, rfl⟩
    rw [(Submodule.mem_dualAnnihilator φ).mp hφ _ hu, neg_zero, LinearMap.zero_apply]

/-- The ordinary dual of Lie coinvariants is canonically the invariant subspace
of the ordinary contragredient, without finite-dimensionality assumptions. -/
def dualActionCoinvariantsEquiv :
    Module.Dual ℂ (ActionCoinvariants ρ) ≃ₗ[ℂ] actionInvariantSubmodule τ :=
  (actionCoinvariantRelations ρ).dualQuotEquivDualAnnihilator.trans
    (LinearEquiv.ofEq _ _ (dualActionInvariant_eq_annihilator ρ τ hτ).symm)

@[simp] theorem dualActionCoinvariantsEquiv_apply
    (φ : Module.Dual ℂ (ActionCoinvariants ρ)) (u : U) :
    (dualActionCoinvariantsEquiv ρ τ hτ φ : Module.Dual ℂ U) u =
      φ ((actionCoinvariantRelations ρ).mkQ u) := rfl

end ClassicalFPP.LieCochain
