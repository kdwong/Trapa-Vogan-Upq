import Upq.CompactPieri

/-! # Dominance and the first compact changes -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L M : Space n} {γ δ : Weight n}

theorem partial_box (i k : Fin n) : ∑ j ∈ Iic k, box i j = if i ≤ k then 1 else 0 := by
  simp [box]

theorem partial_changed (γ : Weight n) (i j k : Fin n) :
    ∑ l ∈ Iic k, (γ + box i - box j) l =
      (∑ l ∈ Iic k, γ l) + (if i ≤ k then 1 else 0) - (if j ≤ k then 1 else 0) := by
  simp only [Pi.sub_apply,Pi.add_apply,sum_sub_distrib,sum_add_distrib,partial_box]

theorem Simple.kill_highest (h : L.Simple γ) {v : L.V} (hv : v ∈ L.weight γ)
    (i j : Fin n) (hij : i < j) : L.E i j v = 0 := by
  by_contra hn
  have hh := External.dominance h (h.rational.shift i j hv) hn i
  rw [partial_changed,if_pos le_rfl,if_neg hij.not_ge] at hh
  omega

theorem Simple.first_change (h : L.Simple δ) {i j : Fin n}
    (he : δ = γ - box j + box i) {v : L.V} (hv : v ∈ L.weight γ) (hn : v ≠ 0) :
    i ≤ j := by
  by_contra! hlt
  have hh := External.dominance h hv hn j
  rw [he,sub_add_eq_add_sub,partial_changed,if_neg hlt.not_ge,if_pos le_rfl] at hh
  omega

theorem Simple.first_or_same (h : L.Simple δ) {β : Weight n}
    (hβ : Subtract γ β) (hd : AddBox β δ) {v : L.V} (hv : v ∈ L.weight γ)
    (hn : v ≠ 0) : First γ δ ∨ δ = γ := by
  obtain ⟨_,j,rfl⟩ := hβ
  obtain ⟨_,i,he⟩ := hd
  rcases (h.first_change he hv hn).eq_or_lt with hj|hj
  · right
    rw [he,hj,sub_add_cancel]
  · exact .inl ⟨h.dominant,i,j,hj,he.trans (sub_add_eq_add_sub _ _ _)⟩

end Upq.Angular.Space
