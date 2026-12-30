import Upq.Forms
import ClassicalFPP.CompactFiniteHom

/-! # The compact case of Theorem 1.1 -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace Upq.UnitaryPair

variable {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-- When the compact tangent fills the Lie algebra, every subcomodule is Lie-stable. -/
theorem simple_of_surjective (hi : X.IsIrreducible) (hk : Function.Surjective G.pair.inclusion) :
    letI := X.coaction
    ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] G.A₀) X.V, S = ⊥ ∨ S = ⊤ := by
  let := X.coaction
  intro S
  exact hi.2 S (Representations.stableSubmoduleOfFullCompact (X := X) hk S).stable

theorem space_eq_top_of_surjective (hi : X.IsIrreducible)
    (hk : Function.Surjective G.pair.inclusion) (τ : Dominant p q) (ho : G.Occurs X τ) :
    G.space X τ = ⊤ := by
  let := X.coaction
  let S := (G.rep τ).isotypicComodule X.coaction
  have hS : S.toSubmodule = G.space X τ := (G.rep τ).isotypicComodule_toSubmodule _
  rw [← hS]
  exact TauCeti.Subcomodule.toSubmodule_eq_top.mpr ((G.simple_of_surjective X hi hk S).resolve_left
    fun h ↦ (G.occurs_iff_space_ne_bot X τ).mp ho
      (hS.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr h)))

theorem unitary_of_surjective (hi : X.IsIrreducible)
    (hk : Function.Surjective G.pair.inclusion) (H : G.Form X)
    (τ : Dominant p q) (ho : G.Occurs X τ) (hn : G.PositiveAt X H τ) :
    X.IsUnitarizable G.context.conjugation := by
  refine ⟨H, fun v ↦ hn v ?_⟩
  rw [G.space_eq_top_of_surjective X hi hk τ ho]
  exact Submodule.mem_top

end Upq.UnitaryPair
