import Upq.CompactTheory
import ClassicalFPP.ComoduleHomCongr

/-! # Finite highest weight spaces imply admissibility -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace Upq.UnitaryPair
open Upq.Compact
variable {p q : ℕ} (G : UnitaryPair p q) (T : Representations.{0} G.pair)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem admissible_of_highest (h : ∀ μ : Dominant p q, FiniteDimensional ℂ (G.hw T μ)) :
    FiniteTypeMultiplicities T.coaction := by
  intro n d hs
  let := T.coaction
  let := d
  let τ : CompactType G.A₀ := ⟨n,d,hs⟩
  obtain ⟨ξ,hξ,e,he⟩ := G.highest.2 τ
  let μ : Dominant p q := ⟨ξ,hξ⟩
  let := (G.rep μ).action
  obtain ⟨x,hx,hn⟩ := G.rep_top μ
  obtain ⟨F,_⟩ := G.evaluation T.coaction μ hx hn
  have hh : G.hw T μ = Compact.highest (G.diff T.coaction) μ := by
    ext x
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun h ↦ by
      rw [G.agreement T i j (same_row h)]
  have hm := h μ
  rw [hh] at hm
  have hf := linearEquivComoduleHomCongr (B := ℂ ⊗[ℝ] G.A₀) e (LinearEquiv.refl ℂ T.V) he.symm
    (by ext; simp)
  exact Module.Finite.of_injective (F.toLinearMap.comp hf.toLinearMap) (F.injective.comp hf.injective)

end Upq.UnitaryPair
end
