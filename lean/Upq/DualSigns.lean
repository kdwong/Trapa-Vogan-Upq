import Upq.DualOrder

/-! # Compact duality for the full form and the first tests -/

namespace Upq.Angular.Opposition
variable {D : Rows}

theorem from_dual (h : positive (dual D)) : positive D := by
  intro n A ha L hl x hx
  have hx' : x ∈ L.reflected.weight A.reflected.γ := by
    rw [Order.γ_reflected]
    exact L.reflected_weight hx
  have hp := h _ ha.reflect L.reflected hl.reflect x hx'
  rw [A.opposite_H L hl x hx] at hp
  exact hp

theorem tests_from_dual (h : tests (dual D)) : tests D := by
  intro n A ha δ hδ L hl x hx
  have hx' : x ∈ L.reflected.weight A.reflected.γ := by
    rw [Order.γ_reflected]
    exact L.reflected_weight hx
  have he : First A.reflected.γ (opposite δ) := by rw [Order.γ_reflected]; exact hδ.opposite
  have hp := h _ ha.reflect _ he L.reflected hl.reflect x hx'
  rw [A.opposite_H L hl.rational x hx] at hp
  exact hp

theorem dual_positive (D : Rows) : positive (dual D) ↔ positive D :=
  ⟨from_dual,fun h ↦ from_dual (by rwa [dual_dual])⟩

theorem dual_tests (D : Rows) : tests (dual D) ↔ tests D :=
  ⟨tests_from_dual,fun h ↦ tests_from_dual (by rwa [dual_dual])⟩

end Upq.Angular.Opposition
