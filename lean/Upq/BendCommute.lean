import Upq.BendScalar

/-! # The commutator correction on the prescribed weight -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (A) (hl : L.Rational) (hx : x ∈ L.contragredient.weight (u+v))
include hl hx

theorem bend_commute {s k : Fin n} (hs : A.earlier s k) :
    (∑ i with A.earlier s i, L.E s i (L.E k s (L.component i x))) =
    L.E k s (∑ i with A.earlier s i, L.E s i (L.component i x)) +
      ((u s:ℂ)+v s) • L.component k x -
      ∑ i with A.earlier s i, L.E k i (L.component i x) := by
  have hn : s ≠ k := fun h ↦ A.not_earlier_self k (h ▸ hs)
  have he := (L.contragredient_weight _ _).mp hx k s
  simp only [Pi.add_apply,box,if_neg hn,add_zero,Int.cast_add] at he
  rw [map_sum,← he]
  have hg : L.E s s (L.component k x) = ∑ i with A.earlier s i,
      if i = k then L.E s s (L.component i x) else 0 := by
    rw [sum_ite_eq',if_pos (mem_filter.mpr ⟨mem_univ k,hs⟩)]
  rw [hg,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hh := hl.bracket s i k s (L.component i x)
  rw [if_pos rfl] at hh
  rw [sub_eq_iff_eq_add.mp hh]
  abel

theorem bend_correction (k : Fin n) :
    (∑ s with A.earlier s k, ∑ i with A.earlier s i, L.E s i (L.E k s (L.component i x))) =
    (∑ s with A.earlier s k, L.E k s (∑ i with A.earlier s i, L.E s i (L.component i x))) +
    (∑ s with A.earlier s k, ((u s:ℂ)+v s) • L.component k x) -
    ((∑ s with A.earlier s k, A.place s • L.E k s (L.component s x)) +
    A.place k • (((u k:ℂ)+v k+1) • L.component k x) +
    ∑ i with A.earlier k i, A.place k • L.E k i (L.component i x)) := by
  have he := (L.contragredient_weight _ _).mp hx k k
  simp only [Pi.add_apply,box,ite_true,Int.cast_add,Int.cast_one] at he
  rw [sum_congr rfl (fun s hs ↦ A.bend_commute hl hx (mem_filter.mp hs).2),sum_sub_distrib,
    sum_add_distrib,A.count_correction k (fun i ↦ L.E k i (L.component i x)),he]

end Order
end Upq.Angular
