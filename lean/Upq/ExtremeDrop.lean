import Upq.DropList
import Upq.ExtremeChains
import Upq.EndpointExterior

/-! # Both directions of the unit change of the extreme endpoint in (49) -/

namespace Upq.Angular.Opposition
open Multiset
variable {D : Rows} {x : Row}

theorem raise_extreme (he : Extreme x D) (hp : positive (x ::ₘ D)) :
    positive (x.nextUpper ::ₘ D) := by
  have hv := x.valid
  have ho : pair (-x.v) (-x.u) = x.dual := by
    ext <;> simp [pair,Row.dual] <;> omega
  have hn : pair (-x.v) (-x.u-1) = x.nextUpper.dual := by
    ext <;> simp [pair,Row.nextUpper,Row.dual] <;> omega
  rw [← dual_positive,dual_cons,← hn]
  apply drop_list
  · rw [ho,← dual_cons,dual_positive]; exact hp
  · rw [ho,← dual_cons,dual_dual,neg_neg]
    apply beyond_upper hp
    intro y hy
    rcases mem_cons.mp hy with rfl|hy
    · exact le_rfl
    · exact he.1 _ hy
  · intro y hy _
    have hm : y.dual ∈ D := by simpa using dual_mem.mpr hy
    have h₁ : -y.v ≤ x.u := he.1 _ hm
    have := y.valid
    omega
  · intro y hy h
    have hm : y.dual ∈ D := by simpa using dual_mem.mpr hy
    have h₁ : -y.v ≤ x.u := he.1 _ hm
    have h₂ : -y.v = x.u → -y.γ ≤ x.γ := by
      intro e
      simpa using he.2 _ hm e
    have := y.valid
    unfold Row.γ at *
    omega

theorem undo_extreme (he : Extreme x D) (hp : positive (x.nextUpper ::ₘ D)) :
    positive (x ::ₘ D) := by
  have hv := x.valid
  have ho : pair x.v (x.u+1) = x.nextUpper := by
    ext <;> simp [pair,Row.nextUpper] <;> omega
  have hn : pair x.v (x.u+1-1) = x := by
    ext <;> simp [pair] <;> omega
  rw [← hn]
  apply drop_list
  · rwa [ho]
  · rw [ho]
    apply beyond_lower ((dual_positive _).mpr hp)
    rw [dual_cons]
    intro y hy
    rcases mem_cons.mp hy with rfl|hy
    · exact le_rfl
    · have hm : y.dual ∈ D := by simpa using dual_mem.mpr hy
      have h₁ : -y.v ≤ x.u := he.1 _ hm
      omega
  · intro y hy h
    have h₁ := he.1 _ hy
    have h₂ := he.2 _ hy
    have := y.valid
    unfold Row.γ at *
    omega
  · intro y hy _
    have := he.1 _ hy
    have := y.valid
    omega

theorem step_both (he : Extreme x D) :
    positive (x ::ₘ D) ↔ positive (x.nextUpper ::ₘ D) :=
  ⟨raise_extreme he,undo_extreme he⟩

end Upq.Angular.Opposition
