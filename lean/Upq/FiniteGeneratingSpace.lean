import Upq.SimpleQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactGenerators

/-! # Finite generation by a subspace of finite dimension -/

noncomputable section
open ClassicalFPP Langlands.HarishChandra Langlands.RealCoveringGroups
namespace Upq.UnitaryPair
variable {p q : ℕ} (G : UnitaryPair p q) (T : Representations.{0} G.pair)
attribute [local instance 100] LieRing.ofAssociativeRing

theorem generated_of_finite (V : Submodule ℂ T.V) [FiniteDimensional ℂ V]
    (h : ∀ N : Submodule ℂ T.V, G.StableLie T N → V ≤ N → N = ⊤) :
    IsFinitelyGeneratedLieAction T.action := by
  let b := Module.finBasis ℂ V
  choose S hv hf using fun i ↦ T.isGK.1.1 (b i).val
  apply finite_generation_of_components T.isGK S hf
  intro B hb
  have he : B.toSubmodule = ⊤ := by
    apply h
    · intro Z v h
      exact B.apply_mem_toSubmodule (FreeMonoid.of (.inr Z)) h
    intro x hx
    have hh := congrArg V.subtype (b.sum_repr ⟨x,hx⟩)
    rw [show x = _ from hh.symm,map_sum]
    exact B.toSubmodule.sum_mem fun i _ ↦ by
      rw [map_smul]
      exact B.toSubmodule.smul_mem _ (hb i (hv i))
  exact Subrepresentation.ext he

end Upq.UnitaryPair
end
