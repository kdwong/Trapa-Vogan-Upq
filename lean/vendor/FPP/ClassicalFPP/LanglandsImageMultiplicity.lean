import ClassicalFPP.Image
import ClassicalFPP.RestrictedRank

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace ClassicalFPP

open Representation

variable {k K T V W Z J : Type*} [Field k] [Monoid K]
  [AddCommGroup T] [Module k T] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]
  [AddCommGroup J] [Module k J]
  (τ : Representation k K T) {ρ : Representation k K V}
  {σ : Representation k K W} {ξ : Representation k K Z} {η : Representation k K J}

/-- Postcomposition by the actual equivariant isomorphism preserves compact multiplicities. -/
def multiplicityPostEquiv (e : ρ.Equiv σ) :
    (τ.IntertwiningMap ρ) ≃ₗ[k] (τ.IntertwiningMap σ) where
  __ := IntertwiningMap.llcomp τ ρ σ e.toIntertwiningMap
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := by ext v; exact e.symm_apply_apply (f v)
  right_inv f := by ext v; exact e.apply_symm_apply (f v)

/-- The image theorem is supplied for the independently defined selected quotient. -/
def selectedImageMultiplicityEquiv (A : ρ.IntertwiningMap σ)
    [IsSemisimpleRepresentation ρ] (e : A.range.toRepresentation.Equiv η) :
    (τ.IntertwiningMap η) ≃ₗ[k] (IntertwiningMap.llcomp τ ρ σ A).range :=
  (multiplicityPostEquiv τ e.symm).trans (imageMultiplicityEquivOfSemisimple A)

theorem selectedImageMultiplicity_finrank (A : ρ.IntertwiningMap σ)
    [IsSemisimpleRepresentation ρ] (e : A.range.toRepresentation.Equiv η) :
    Module.finrank k (τ.IntertwiningMap η) =
      Module.finrank k (IntertwiningMap.llcomp τ ρ σ A).range :=
  (selectedImageMultiplicityEquiv τ A e).finrank_eq

theorem multiplicityMap_comp (B : ρ.IntertwiningMap ξ) (C : ξ.IntertwiningMap σ) :
    IntertwiningMap.llcomp τ ρ σ (C.comp B) =
      (IntertwiningMap.llcomp τ ξ σ C).comp (IntertwiningMap.llcomp τ ρ ξ B) := rfl

/-- Factorization preserves the selected multiplicity when the complementary factor is
injective on the entire contributing multiplicity image. -/
theorem selectedImageMultiplicity_of_factorization (A : ρ.IntertwiningMap σ)
    (B : ρ.IntertwiningMap ξ) (C : ξ.IntertwiningMap σ)
    [IsSemisimpleRepresentation ρ] [FiniteDimensional k (τ.IntertwiningMap ρ)]
    (e : A.range.toRepresentation.Equiv η) (hA : A = C.comp B)
    (hC : Set.InjOn (IntertwiningMap.llcomp τ ξ σ C)
      (IntertwiningMap.llcomp τ ρ ξ B).range) :
    Module.finrank k (τ.IntertwiningMap η) =
      Module.finrank k (IntertwiningMap.llcomp τ ρ ξ B).range := by
  rw [selectedImageMultiplicity_finrank τ A e, hA, multiplicityMap_comp]
  exact finrank_range_comp_of_injOn _ _ hC

end ClassicalFPP
