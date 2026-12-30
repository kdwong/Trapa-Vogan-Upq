import ClassicalFPP.DominantCharacter
import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacters

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [AddCommGroup V] [Module ℂ V]
  (C : PositiveCartan g) (π : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The actual center acts at a parameter in the closed dominant chamber
of the real span of the roots. -/
def HasRealInfinitesimalCharacter : Prop :=
  ∃ Λ : C.DominantRealParameter, HasInfinitesimalCharacter π Λ.centralCharacter

/-- On a nonzero module the central scalars determine a unique dominant
real parameter. -/
theorem hasRealInfinitesimalCharacter_iff_existsUnique [Nontrivial V] :
    C.HasRealInfinitesimalCharacter π ↔
      ∃! Λ : C.DominantRealParameter, HasInfinitesimalCharacter π Λ.centralCharacter := by
  constructor
  · rintro ⟨Λ, hΛ⟩
    refine ⟨Λ, hΛ, fun Μ hΜ ↦ ?_⟩
    apply ClassicalFPP.dominantRealCharacter_unique
    ext z
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact smul_left_injective ℂ hv ((hΜ z v).symm.trans (hΛ z v))
  · rintro ⟨Λ, hΛ, _⟩
    exact ⟨Λ, hΛ⟩

end ClassicalFPP.PositiveCartan
