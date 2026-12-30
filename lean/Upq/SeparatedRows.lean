import Upq.AngularSides
import Upq.DeletionReduction

/-! # The presentations at a lower extremal row -/

noncomputable section
open Multiset Finset
namespace Upq.Angular
open Opposition
variable {n a b : ℕ} {A : Order n} {x : Row} {D R : Rows}
    {S : Sides n a b} {j : Fin (n+1)}

theorem Order.Presents.ordered (ha : A.Presents D) {i j : Fin n}
    (h : A.σ.symm i ≤ A.σ.symm j) : A.ν j ≤ A.ν i := by
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using ha.2.2 h

theorem Order.CutAt.insert (hc : A.CutAt x.γ j) (ha : A.Presents D) :
    ∃ k, (A.adjoinAt x j k).Presents (x ::ₘ D) := by
  obtain ⟨k,hk⟩ := insertion_point ha.2.2 x.radius
  refine ⟨k,by rw [adjoin_rows,ha.1],hc.dominant ha.2.1 (.inl rfl) k,?_⟩
  intro i l h
  rcases k.eq_self_or_eq_succAbove i with hi|⟨i',hi⟩ <;>
    rcases k.eq_self_or_eq_succAbove l with hl|⟨l',hl⟩ <;> subst i <;> subst l
  · exact le_rfl
  · simp only [Function.comp_apply,ν,adjoin_label,adjoin_labels,adjoin_new,adjoin_old]
    exact (hk _).2 (lt_of_le_of_ne h (Fin.succAbove_ne _ _).symm)
  · simp only [Function.comp_apply,ν,adjoin_label,adjoin_labels,adjoin_new,adjoin_old]
    exact (hk _).1 (lt_of_le_of_ne h (Fin.succAbove_ne _ _))
  · simp only [Function.comp_apply,ν,adjoin_labels,adjoin_old]
    exact ha.2.2 (Fin.succAbove_le_succAbove_iff.mp h)

namespace Sides

theorem left_angle (hc : A.CutAt x.γ S.mark) (i) : x.γ ≤ A.γ (S.left i) :=
  (hc _).1 (S.l_lt i)
theorem right_angle (hc : A.CutAt x.γ S.mark) (k) : A.γ (S.right k) < x.γ :=
  (hc _).2 (S.lt_r k)

theorem row_sum (S : Sides n a b) (A : Order n) :
    A.rows = dual (S.L A).rows + (S.R A).rows := by
  rw [Order.rows,← collected_rows,S.sum,collected_rows,collected_rows]
  simp [dual,Order.rows,L,R,Function.comp_def]

theorem separated (h : LowerCut A x D R) (hc : A.CutAt x.γ S.mark) :
    (S.L A).Presents (dual D) ∧ (S.R A).Presents R := by
  have e := (S.row_sum A).symm.trans h.present.1
  let p (y : Row) := x.γ ≤ y.γ
  have hl : Multiset.filter p (dual (S.L A).rows) = dual (S.L A).rows := by
    apply Multiset.filter_eq_self.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    change x.γ ≤ (A.row (S.left i)).dual.dual.γ
    rw [Row.dual_dual]
    exact left_angle hc i
  have hr : Multiset.filter p (S.R A).rows = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro y hy
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hy
    exact (right_angle hc k).not_ge
  have eq := congrArg (Multiset.filter p) e
  rw [Multiset.filter_add,hl,hr,add_zero,Multiset.filter_add,
      Multiset.filter_eq_self.mpr (show ∀ y ∈ D, p y from h.left),
      Multiset.filter_eq_nil.mpr (show ∀ y ∈ R, ¬p y from fun y hy ↦ (h.right y hy).not_ge),
      add_zero] at eq
  rw [eq] at e
  refine ⟨⟨by rw [← eq,dual_dual],?_,?_⟩,⟨add_left_cancel e,?_,?_⟩⟩
  · intro i k hik
    simp only [Lγ,neg_le_neg_iff]
    exact h.present.2.1 (S.left_anti.antitone hik)
  · intro i k hik
    simp only [Function.comp_apply,Lν]
    exact h.present.ordered ((S.Lsort A).monotone hik)
  · exact h.present.2.1.comp_monotone S.right_mono.monotone
  · intro i k hik
    simp only [Function.comp_apply,Rν]
    exact h.present.ordered ((S.Rsort A).monotone hik)

end Sides
end Upq.Angular
