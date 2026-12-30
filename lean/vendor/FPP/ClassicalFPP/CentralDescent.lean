import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Data.Complex.Basic

noncomputable section

namespace ClassicalFPP

open Representation

variable {k G H U V : Type*} [Field k] [Group G] [Group H]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- Inflation along a surjection preserves and reflects every intertwining map. -/
def inflationHomEquiv (π : G →* H) (hπ : Function.Surjective π)
    (ρ : Representation k H U) (σ : Representation k H V) :
    IntertwiningMap (ρ.comp π) (σ.comp π) ≃ₗ[k] IntertwiningMap ρ σ where
  toFun f := ⟨f.toLinearMap, fun h ↦ by
    obtain ⟨g, rfl⟩ := hπ h
    exact f.isIntertwining' g⟩
  invFun f := ⟨f.toLinearMap, fun g ↦ f.isIntertwining' (π g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Representations trivial on a normal subgroup descend uniquely to the quotient.
This applies in particular to finite central kernels. -/
theorem centralKernel_descent (D : Subgroup G) [D.Normal] (ρ : Representation k G V) :
    (∃! σ : Representation k (G ⧸ D) V, σ.comp (QuotientGroup.mk' D) = ρ) ↔ D ≤ ρ.ker := by
  constructor
  · rintro ⟨σ, hσ, _⟩ d hd
    change ρ d = 1
    rw [← hσ]
    change σ (d : G ⧸ D) = 1
    rw [(QuotientGroup.eq_one_iff d).mpr hd, map_one]
  · intro hD
    refine ⟨QuotientGroup.lift D ρ hD, rfl, fun σ hσ ↦ ?_⟩
    apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
    exact DFunLike.congr_fun hσ g

/-- A subspace is invariant before inflation if and only if it is invariant afterwards. -/
theorem invariant_subspace_inflation_iff (π : G →* H) (hπ : Function.Surjective π)
    (ρ : Representation k H V) (S : Submodule k V) :
    (∀ g v, v ∈ S → ρ (π g) v ∈ S) ↔ ∀ h v, v ∈ S → ρ h v ∈ S := by
  constructor
  · intro hs h
    obtain ⟨g, rfl⟩ := hπ h
    exact hs g
  · intro hs g
    exact hs (π g)

/-- Preservation of a sesquilinear form is equivalent before and after inflation. -/
theorem hermitian_invariance_inflation_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : G →* H) (hπ : Function.Surjective π) (ρ : Representation ℂ H V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) :
    (∀ g v w, b (ρ (π g) v) (ρ (π g) w) = b v w) ↔
      ∀ h v w, b (ρ h v) (ρ h w) = b v w := by
  constructor
  · intro hb h
    obtain ⟨g, rfl⟩ := hπ h
    exact hb g
  · intro hb g
    exact hb (π g)

end ClassicalFPP
