import ClassicalFPP.FiniteDirectSumCompleteReducibility
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Equivariant sections by the existing complete reducibility theorem. -/

noncomputable section
open LieAlgebra LieModule
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace ClassicalFPP
attribute [local instance] LieRing.ofAssociativeRing
universe u v

/-- A nonzero Lie homomorphism to an irreducible module is surjective. -/
theorem nonzero_lieModuleHom_to_irreducible_surjective
    {L M N : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    [AddCommGroup N] [Module ℂ N] [LieRingModule L N] [LieModule ℂ L N]
    [LieModule.IsIrreducible ℂ L N]
    (f : M →ₗ⁅ℂ,L⁆ N) (hf : f ≠ 0) : Function.Surjective f := by
  have hrange : f.range = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top f.range).resolve_left fun hbot ↦ hf (by
      apply LieModuleHom.ext
      intro x
      change f x = 0
      have hx : f x ∈ f.range := ⟨x, rfl⟩
      simpa only [hbot, LieSubmodule.mem_bot] using hx)
  exact LinearMap.range_eq_top.mp (congrArg LieSubmodule.toSubmodule hrange)

/-- Every surjective homomorphism from a finite-dimensional module has an
equivariant right inverse when the existing complete reducibility criterion
holds. The section is constructed from an equivariant projection onto its kernel. -/
theorem exists_lieModuleHom_rightInverse_of_surjective
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {M : Type u} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M]
    [LieRingModule L M] [LieModule ℂ L M]
    {N : Type v} [AddCommGroup N] [Module ℂ N] [LieRingModule L N] [LieModule ℂ L N]
    (h : TauCeti.HasInvariantOutsideIrreducible.{u} ℂ L)
    (f : M →ₗ⁅ℂ,L⁆ N) (hf : Function.Surjective f) :
    ∃ j : N →ₗ⁅ℂ,L⁆ M, ∀ y, f (j y) = y := by
  obtain ⟨s, hs₀⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have hs (y : N) : f (s y) = y := LinearMap.congr_fun hs₀ y
  obtain ⟨p, hpker, hpId, hpLie⟩ := h.exists_equivariant_projection f.ker
  have hfp (x : M) : f (p x) = 0 := hpker x
  let J : N →ₗ[ℂ] M := (LinearMap.id - p).comp s
  have hJL (X : L) (y : N) : J ⁅X, y⁆ = ⁅X, J y⁆ := by
    have hdef : s ⁅X, y⁆ - ⁅X, s y⁆ ∈ f.ker := by
      change f (s ⁅X, y⁆ - ⁅X, s y⁆) = 0
      calc
        f (s ⁅X, y⁆ - ⁅X, s y⁆) = f (s ⁅X, y⁆) - f ⁅X, s y⁆ :=
          f.toLinearMap.map_sub _ _
        _ = ⁅X, y⁆ - ⁅X, y⁆ := congrArg₂ (fun a b : N ↦ a - b) (hs ⁅X, y⁆)
          ((f.map_lie X (s y)).trans (congrArg (fun a : N ↦ ⁅X, a⁆) (hs y)))
        _ = 0 := sub_self _
    have hpoint : p (s ⁅X, y⁆) - p ⁅X, s y⁆ = s ⁅X, y⁆ - ⁅X, s y⁆ :=
      (p.map_sub _ _).symm.trans (hpId _ hdef)
    have hswap : s ⁅X, y⁆ - p (s ⁅X, y⁆) = ⁅X, s y⁆ - p ⁅X, s y⁆ := by
      calc
        s ⁅X, y⁆ - p (s ⁅X, y⁆) =
            (s ⁅X, y⁆ - ⁅X, s y⁆) - (p (s ⁅X, y⁆) - p ⁅X, s y⁆) +
              (⁅X, s y⁆ - p ⁅X, s y⁆) := by abel
        _ = ⁅X, s y⁆ - p ⁅X, s y⁆ := by rw [hpoint, sub_self, zero_add]
    change s ⁅X, y⁆ - p (s ⁅X, y⁆) = ⁅X, s y - p (s y)⁆
    rw [lie_sub]
    exact hswap.trans (congrArg (fun a : M ↦ ⁅X, s y⁆ - a) (hpLie X (s y)))
  let j : N →ₗ⁅ℂ,L⁆ M := { J with map_lie' := fun {X y} ↦ hJL X y }
  refine ⟨j, fun y ↦ ?_⟩
  change f (s y - p (s y)) = y
  exact (f.toLinearMap.map_sub _ _).trans
    ((congrArg₂ (fun a b : N ↦ a - b) (hs y) (hfp (s y))).trans (sub_zero y))

end ClassicalFPP
