import Upq.AngularCut
import Upq.RowMatching
import Upq.DualOrder

/-! # The two ordered intervals separated by a marked position -/

noncomputable section
open Equiv Finset
namespace Upq.Angular

/-- On the left we use the order appropriate to the contragredient. -/
structure Sides (n a b : ℕ) where
  mark : Fin (n+1)
  idx : Fin a ⊕ Fin b ≃ Fin n
  rev : StrictAnti (fun i ↦ idx (.inl i))
  inc : StrictMono (fun i ↦ idx (.inr i))
  before : ∀ i, mark.succAbove (idx (.inl i)) < mark
  after : ∀ i, mark < mark.succAbove (idx (.inr i))

namespace Sides
variable {n a b : ℕ}

theorem exists_at (j : Fin (n+1)) : ∃ a b, ∃ (S : Sides n a b), S.mark = j := by
  let a := j.val
  let b := n-a
  have hab : a+b=n := by unfold b a; omega
  let e := ((Equiv.sumCongr (Fin.revPerm (n := a)) (Equiv.refl (Fin b))).trans
    finSumFinEquiv).trans (finCongr hab)
  have el (i : Fin a) : (e (.inl i)).val = i.rev.val := rfl
  have er (i : Fin b) : (e (.inr i)).val = a+i.val := rfl
  refine ⟨a,b,⟨j,e,?_,?_,?_,?_⟩,rfl⟩
  · intro i k h
    exact Fin.lt_def.mpr (show (e (.inl k)).val < (e (.inl i)).val by
      rw [el,el]; exact Fin.rev_lt_rev.mpr h)
  · intro i k h
    exact Fin.lt_def.mpr (show (e (.inr i)).val < (e (.inr k)).val by
      rw [er,er]; exact Nat.add_lt_add_left h _)
  · intro i
    rw [Fin.succAbove_lt_iff_castSucc_lt,Fin.lt_def,Fin.val_castSucc,el]
    exact i.rev.isLt
  · intro i
    rw [Fin.lt_succAbove_iff_le_castSucc,Fin.le_def,Fin.val_castSucc,er]
    exact Nat.le_add_right _ _

variable (S : Sides n a b)
def left (i : Fin a) := S.idx (.inl i)
def right (k : Fin b) := S.idx (.inr k)
def l (i : Fin a) := S.mark.succAbove (S.left i)
def r (k : Fin b) := S.mark.succAbove (S.right k)

theorem left_anti : StrictAnti S.left := S.rev
theorem right_mono : StrictMono S.right := S.inc
theorem l_anti : StrictAnti S.l := fun _ _ h ↦ Fin.succAbove_lt_succAbove_iff.mpr (S.rev h)
theorem r_mono : StrictMono S.r := fun _ _ h ↦ Fin.succAbove_lt_succAbove_iff.mpr (S.inc h)
theorem l_lt (i) : S.l i < S.mark := S.before i
theorem lt_r (k) : S.mark < S.r k := S.after k
theorem lr (i k) : S.l i < S.r k := (S.l_lt i).trans (S.lt_r k)
theorem left_right (i k) : S.left i < S.right k := Fin.succAbove_lt_succAbove_iff.mp (S.lr i k)

theorem cases (j : Fin n) : (∃ i, j = S.left i) ∨ (∃ k, j = S.right k) := by
  obtain ⟨i|k,rfl⟩ := S.idx.surjective j
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨k,rfl⟩

theorem sum {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ j, f j = ∑ i, f (S.left i) + ∑ k, f (S.right k) := by
  rw [← S.idx.sum_comp f,Fintype.sum_sum_type]
  rfl

variable (A : Order n)
def L : Order a where
  row i := (A.row (S.left i)).dual
  σ := Tuple.sort (A.σ.symm ∘ S.left)
def R : Order b where
  row k := A.row (S.right k)
  σ := Tuple.sort (A.σ.symm ∘ S.right)

@[simp] theorem Lγ (i) : (S.L A).γ i = -A.γ (S.left i) := Row.dual_γ _
@[simp] theorem Rγ (k) : (S.R A).γ k = A.γ (S.right k) := rfl
@[simp] theorem Lν (i) : (S.L A).ν i = A.ν (S.left i) := by
  exact Row.radius_dual _
@[simp] theorem Rν (k) : (S.R A).ν k = A.ν (S.right k) := rfl

theorem Lsort : StrictMono (A.σ.symm ∘ S.left ∘ (S.L A).σ) :=
  (Tuple.monotone_sort (A.σ.symm ∘ S.left)).strictMono_of_injective
    ((A.σ.symm.injective.comp S.left_anti.injective).comp (S.L A).σ.injective)
theorem Rsort : StrictMono (A.σ.symm ∘ S.right ∘ (S.R A).σ) :=
  (Tuple.monotone_sort (A.σ.symm ∘ S.right)).strictMono_of_injective
    ((A.σ.symm.injective.comp S.right_mono.injective).comp (S.R A).σ.injective)

@[simp] theorem L_earlier (i k) : (S.L A).earlier i k ↔ A.earlier (S.left i) (S.left k) := by
  simpa only [Order.earlier,Function.comp_apply,Equiv.apply_symm_apply] using
    ((S.Lsort A).lt_iff_lt (a := (S.L A).σ.symm i) (b := (S.L A).σ.symm k)).symm
@[simp] theorem R_earlier (i k) : (S.R A).earlier i k ↔ A.earlier (S.right i) (S.right k) := by
  simpa only [Order.earlier,Function.comp_apply,Equiv.apply_symm_apply] using
    ((S.Rsort A).lt_iff_lt (a := (S.R A).σ.symm i) (b := (S.R A).σ.symm k)).symm

end Sides
end Upq.Angular
