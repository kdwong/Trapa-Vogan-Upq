import Upq.ExtremeTests

/-! # Both choices of the deleted row in Proposition 10.2 -/

namespace Upq.Angular.Opposition
variable {D : Rows} {x : Row}

/-- Among rows of maximal upper endpoint take one with largest angular
weight. Among rows of minimal lower endpoint take one with smallest angular
weight. Either deletion preserves all first compact tests. -/
theorem delete_endpoint
    (he : ((∀ y ∈ D, y.u ≤ x.u) ∧ ∀ y ∈ D, y.u = x.u → y.γ ≤ x.γ) ∨
          ((∀ y ∈ D, x.v ≤ y.v) ∧ ∀ y ∈ D, y.v = x.v → x.γ ≤ y.γ))
    (ht : tests (x ::ₘ D)) : tests D := by
  rcases he with hu | ⟨hv,htie⟩
  · exact delete_tests hu ht
  have hd : Extreme x.dual (dual D) := by
    constructor
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
      exact neg_le_neg (hv y hy)
    · intro z hz eq
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
      rw [Row.dual_γ,Row.dual_γ,neg_le_neg_iff]
      exact htie y hy (neg_injective eq)
  apply tests_from_dual
  apply delete_tests hd
  rw [← dual_cons]
  exact (dual_tests _).mpr ht

end Upq.Angular.Opposition
