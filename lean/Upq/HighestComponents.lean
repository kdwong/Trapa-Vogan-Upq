import Upq.DominanceBox
import Upq.CasimirIncrement
import Upq.TriangleInverse

/-! # The components of a highest weight vector in the first Pieri space -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {w : L.Bundle}

theorem highest_component (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    {i j : Fin n} (h : i < j) (k : Fin n) :
    L.E i j (L.component k w) = if i = k then -L.component j w else 0 := by
  have he := congrArg (L.component k) (hk i j h)
  rw [L.defining_apply,map_zero] at he
  split_ifs at he ⊢
  · exact eq_neg_of_add_eq_zero_left he
  · exact (add_zero _).symm.trans he

theorem index_unique (ha : Antitone γ) (i j : Fin n)
    (he : casimirValue (γ - box i) = casimirValue (γ - box j)) : i = j := by
  have hi := casimir_increment (γ - box i) i
  have hj := casimir_increment (γ - box j) j
  simp only [sub_add_cancel,Pi.sub_apply,box,if_true,he] at hi hj
  have he' : (γ i - 1 : ℤ) - i.val = γ j - 1 - j.val := by
    have h := mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (add_left_cancel (hi.symm.trans hj))
    exact_mod_cast h
  rcases lt_trichotomy i j with h|h|h
  · have := ha h.le
    omega
  · exact h
  · have := ha h.le
    omega

theorem greatest_component {j : Fin n} (ha : Antitone γ) (hl : L.Simple (γ-box j))
    (hw : w ∈ L.defining.weight γ) (hk : ∀ i k, i < k → L.defining.E i k w = 0)
    (hn : w ≠ 0) : L.component j w ≠ 0 ∧ ∀ i, j < i → L.component i w = 0 := by
  classical
  obtain ⟨i,hi,hm⟩ := exists_max_image _ id (Order.support_nonempty L hn)
  have hi' := (mem_filter.mp hi).2
  have ht (k) (hik : i < k) : L.component k w = 0 := by
    by_contra hk'
    exact hik.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hk'⟩))
  have hh (a b) (hab : a < b) : L.E a b (L.component i w) = 0 := by
    rw [highest_component hk hab]
    split
    · subst a
      rw [ht b hab,neg_zero]
    · rfl
  have he := quadratic_highest hl.rational ((L.defining_weight γ w).mp hw i) hh
  rw [hl.quadratic] at he
  have hj := index_unique ha i j (smul_left_injective ℂ hi' he.symm)
  exact hj ▸ And.intro hi' ht

end Upq.Angular.Space
