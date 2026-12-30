import Upq.RowMatching
import Upq.GeneratedHighest

/-! # The two sets of labels of a parabolic subgroup -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}

structure FrontSplit (C : Order m) (B : Order n) (g : ℕ) where
  e : Fin g ⊕ Fin n ≃ Fin m
  first : ∀ i, (C.σ.symm (e (.inl i))).val = i.val
  rest : ∀ j, (C.σ.symm (e (.inr j))).val = g + (B.σ.symm j).val
  tail_row : ∀ j, C.row (e (.inr j)) = B.row j

namespace FrontSplit
variable (S : FrontSplit C B g)
def head (i : Fin g) := S.e (.inl i)
def old (j : Fin n) := S.e (.inr j)
theorem inj_head : Function.Injective S.head := S.e.injective.comp Sum.inl_injective
theorem inj_old : Function.Injective S.old := S.e.injective.comp Sum.inr_injective
theorem ne (i j) : S.head i ≠ S.old j := S.e.injective.ne (by simp)
theorem old_γ (j) : C.γ (S.old j) = B.γ j := congrArg Row.γ (S.tail_row j)
theorem cases {P : Fin m → Prop} (x : Fin m) (h : ∀ i, P (S.head i))
    (k : ∀ j, P (S.old j)) : P x := by
  obtain ⟨i,rfl⟩ := S.e.surjective x
  exact Sum.rec h k i

theorem sum {V : Type} [AddCommMonoid V] (f : Fin m → V) :
    ∑ i, f i = (∑ i, f (S.head i)) + ∑ j, f (S.old j) := by
  rw [← S.e.sum_comp f,Fintype.sum_sum_type]
  rfl

theorem initial (i) : C.initialLabel g (S.head i) := by
  unfold initialLabel head
  rw [S.first]
  exact i.isLt
theorem later (j) : ¬ C.initialLabel g (S.old j) := by
  unfold initialLabel old
  rw [S.rest]
  omega
theorem of_initial {x} (hx : C.initialLabel g x) : ∃ i, x = S.head i := by
  obtain ⟨i,rfl⟩ := S.e.surjective x
  cases i with
  | inl i => exact ⟨i,rfl⟩
  | inr j => exact (S.later j hx).elim

theorem lt (i j) : C.earlier (S.head i) (S.head j) ↔ i < j := by
  simp only [earlier,head,Fin.lt_def,S.first]
theorem before (i j) : C.earlier (S.head i) (S.old j) := by
  rw [earlier,Fin.lt_def,head,old,S.first,S.rest]
  omega
theorem after (j i) : ¬ C.earlier (S.old j) (S.head i) := (S.before i j).not_ge ∘ le_of_lt
theorem old_lt (j k) : C.earlier (S.old j) (S.old k) ↔ B.earlier j k := by
  simp only [earlier,Fin.lt_def,old,S.rest,add_lt_add_iff_left]

end FrontSplit
end Upq.Angular.Order
