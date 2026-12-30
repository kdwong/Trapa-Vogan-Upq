import Upq.BendDiagonal

/-! # Double sums in the partial transpose -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A L) (u v : Weight n) (z : ℝ) (x : L.Bundle) (k : Fin n)

theorem bend_off {s i : Fin n} (h : A.earlier s i) :
    -L.E s i (L.entry3 s k i (A.bendUpper L v z x)) =
      (if s = k then A.bendCoeff v z k • L.E k i (L.component i x) else 0) +
      if A.earlier s k then L.E s i (L.E k s (L.component i x)) else 0 := by
  have hn : s ≠ i := fun he ↦ A.not_earlier_self i (he ▸ h)
  rw [bendUpper,up_cup,if_neg hn,sub_zero,map_sub,neg_sub]
  by_cases hs : s = k
  · subst s
    simp [not_earlier_self]
  rw [if_neg hs,if_neg hs,smul_zero,map_zero,sub_zero,zero_add]
  split <;> simp

theorem bend_double :
    -(∑ s, ∑ i with A.earlier s i, L.E s i (L.entry3 s k i (A.bendUpper L v z x))) =
    (∑ i with A.earlier k i, A.bendCoeff v z k • L.E k i (L.component i x)) +
    ∑ s with A.earlier s k, ∑ i with A.earlier s i, L.E s i (L.E k s (L.component i x)) := by
  rw [← sum_neg_distrib]
  trans ∑ s, ((if s = k then
    ∑ i with A.earlier k i, A.bendCoeff v z k • L.E k i (L.component i x) else 0) +
    if A.earlier s k then
      ∑ i with A.earlier s i, L.E s i (L.E k s (L.component i x)) else 0)
  · apply sum_congr rfl
    intro s _
    rw [← sum_neg_distrib,sum_congr rfl (fun i hi ↦
      A.bend_off L v z x k (mem_filter.mp hi).2),sum_add_distrib]
    by_cases h : s = k
    · subst s
      simp [not_earlier_self]
    by_cases h' : A.earlier s k <;> simp [h,h']
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),← sum_filter]

end Order
end Upq.Angular
