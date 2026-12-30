import ClassicalFPP.RationalTopLieCycles
import Mathlib.Algebra.Module.Submodule.Equiv

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W U V : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (σ : W →ₗ[ℂ] Module.End ℂ V)

/-- An invertible intertwiner restricts canonically to the Lie-invariant subspaces. -/
def actionInvariantEquiv (E : U ≃ₗ[ℂ] V) (hE : ∀ x u, E (ρ x u) = σ x (E u)) :
    actionInvariantSubmodule ρ ≃ₗ[ℂ] actionInvariantSubmodule σ := by
  have h : actionInvariantSubmodule ρ = (actionInvariantSubmodule σ).comap E.toLinearMap := by
    ext u
    simp only [Submodule.mem_comap, mem_actionInvariantSubmodule, LinearEquiv.coe_coe]
    constructor
    · intro hu x
      rw [← hE, hu x, map_zero]
    · intro hu x
      apply E.injective
      rw [hE, hu x, map_zero]
  exact (LinearEquiv.ofEq _ _ h).trans (E.ofSubmodule' (actionInvariantSubmodule σ))

@[simp] theorem actionInvariantEquiv_coe (E : U ≃ₗ[ℂ] V)
    (hE : ∀ x u, E (ρ x u) = σ x (E u)) (u : actionInvariantSubmodule ρ) :
    (actionInvariantEquiv ρ σ E hE u : V) = E u := rfl

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] [FiniteDimensional ℂ W]
  (c : TauCeti.Comodule ℂ B W) (d : TauCeti.Comodule ℂ B U) (f : TauCeti.Comodule ℂ B V)
  (hB : AlgebraicPointsSeparate B)
  (hρ : ∀ (p : B →ₐ[ℂ] ℂ) x u, atPoint p d (ρ x u) = ρ (atPoint p c x) (atPoint p d u))
  (hσ : ∀ (p : B →ₐ[ℂ] ℂ) x v, atPoint p f (σ x v) = σ (atPoint p c x) (atPoint p f v))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of an invertible rational intertwiner to Lie invariants remains colinear. -/
def actionInvariantEquivHom (E : U ≃ₗ[ℂ] V) (hE : ∀ x u, E (ρ x u) = σ x (E u))
    (hC : E.toLinearMap.rTensor B ∘ₗ d.coact = f.coact ∘ₗ E.toLinearMap) :
    letI := actionInvariantComodule c d ρ hB hρ
    letI := actionInvariantComodule c f σ hB hσ
    Hom ℂ B (actionInvariantSubmodule ρ) (actionInvariantSubmodule σ) := by
  letI := actionInvariantComodule c d ρ hB hρ
  letI := actionInvariantComodule c f σ hB hσ
  let e := actionInvariantEquiv ρ σ E hE
  refine ⟨e.toLinearMap, colinear_of_algebraicPoints hB _ ?_⟩
  intro p u
  apply Subtype.ext
  calc
    (e (atPoint p (actionInvariantComodule c d ρ hB hρ) u) : V) =
        E (atPoint p (actionInvariantComodule c d ρ hB hρ) u : U) := actionInvariantEquiv_coe _ _ _ _ _
    _ = E (atPoint p d (u : U)) := congrArg E
      (atPoint_natural p (actionInvariantSubmodule ρ).subtype
        (actionInvariantSubmodule_colinear c d ρ hB hρ) u).symm
    _ = atPoint p f (E u) := (atPoint_natural p E.toLinearMap hC u).symm
    _ = (atPoint p (actionInvariantComodule c f σ hB hσ) (e u) : V) :=
      atPoint_natural p (actionInvariantSubmodule σ).subtype
        (actionInvariantSubmodule_colinear c f σ hB hσ) (e u)

@[simp] theorem actionInvariantEquivHom_toLinearMap (E : U ≃ₗ[ℂ] V)
    (hE : ∀ x u, E (ρ x u) = σ x (E u))
    (hC : E.toLinearMap.rTensor B ∘ₗ d.coact = f.coact ∘ₗ E.toLinearMap) :
    letI := actionInvariantComodule c d ρ hB hρ
    letI := actionInvariantComodule c f σ hB hσ
    (actionInvariantEquivHom ρ σ c d f hB hρ hσ E hE hC).toLinearMap =
      (actionInvariantEquiv ρ σ E hE).toLinearMap := rfl

end ClassicalFPP.LieCochain
