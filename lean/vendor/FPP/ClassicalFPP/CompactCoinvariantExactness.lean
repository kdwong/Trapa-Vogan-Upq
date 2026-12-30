import ClassicalFPP.CompactCoinvariants
import Mathlib.Algebra.Exact.Basic

noncomputable section

namespace ClassicalFPP.CompactHecke

open TauCeti.Comodule

variable {C V W X ι : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ C V]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ C W]
  [AddCommGroup X] [Module ℂ X] [TauCeti.Comodule ℂ C X]
  (D : ι → TauCeti.Subcoalgebra ℂ C) (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

include D hD i₀ h₀ in
/-- Rational compact coinvariants preserve exactness by normalized averaging. -/
theorem coinvariantMap_exact (F : Hom ℂ C V W) (G : Hom ℂ C W X)
    (h : Function.Exact F.toLinearMap G.toLinearMap) :
    Function.Exact (coinvariantMap F) (coinvariantMap G) := by
  intro x
  constructor
  · intro hx
    let E := coinvariantsEquivInvariants (V := W) D hD i₀ h₀
    have he := coinvariantsEquivInvariants_natural D hD i₀ h₀ G x
    rw [hx, map_zero] at he
    obtain ⟨v, hv⟩ := (h (E x : W)).mp he.symm
    refine ⟨(coinvariantRelations C V).mkQ v, E.injective (Subtype.ext ?_)⟩
    rw [coinvariantsEquivInvariants_natural, coinvariantsEquivInvariants_mkQ,
      map_averageAtTrivial D hD i₀ F v, hv]
    exact averageAtTrivial_of_invariant D hD i₀ h₀ _ ((mem_invariantVectors_iff (C := C) _).mp (E x).property)
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := (coinvariantRelations C V).mkQ_surjective y
    rw [coinvariantMap_mkQ, coinvariantMap_mkQ, (h (F.toLinearMap v)).mpr ⟨v, rfl⟩, map_zero]

end ClassicalFPP.CompactHecke
