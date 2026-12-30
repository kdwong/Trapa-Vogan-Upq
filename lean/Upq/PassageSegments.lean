import Upq.FrontOriented
import Upq.LargeDisplacement

/-! # The two segments determined by a marked position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

def labelsFrom (A : Order n) (k : Fin (n+1)) :=
  ((List.finRange n).drop k.val).map A.σ

@[simp] theorem from_zero (A : Order n) : A.labelsFrom 0 = A.labels := by
  simp [labelsFrom,labels]

@[simp] theorem from_last (A : Order n) : A.labelsFrom (Fin.last n) = [] := by
  simp [labelsFrom]

theorem from_next (A : Order n) (i : Fin n) :
    A.labelsFrom i.castSucc = A.σ i :: A.labelsFrom i.succ := by
  unfold labelsFrom
  rw [Fin.val_succ,Fin.val_castSucc,List.drop_eq_getElem_cons (by simp),
    List.map_cons,List.getElem_finRange]
  rfl

theorem labels_split (A : Order n) (k : Fin (n+1)) :
    A.labels = A.labelsTo k ++ A.labelsFrom k := by
  rw [labels,labelsTo,labelsFrom,← List.map_append,List.take_append_drop]

theorem labels_before (A : Order n) (i : Fin n) (k : Fin (n+1)) :
    A.σ i ∈ A.labelsTo k ↔ i.castSucc < k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [labels_next,List.mem_append,ih,List.mem_singleton,A.σ.injective.eq_iff]
    change (i.val < j.val ∨ i = j) ↔ i.val < j.val + 1
    omega

theorem passage_radius (A : Order n) (x : Row) (i : Fin n) :
    passage A.upperEnd A.lowerEnd x.u x.v i = x.radius - A.ν i := rfl

theorem presents_split (hb : ∀ i, A.γ i ≤ x.γ) (ha : (A.prepend x k).Presents D) :
    A.SplitAt A.upperEnd A.lowerEnd x.u x.v (A.labelsTo k) (A.labelsFrom k) := by
  refine ⟨rfl,hb,A.labels_split k,?_,?_⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := A.σ.surjective j
    have he := ha.2.2 (Fin.succAbove_lt_iff_castSucc_lt k i |>.mpr
      ((A.labels_before i k).mp hj)).le
    rw [passage_radius,sub_nonpos]
    simpa only [Function.comp_apply,ν,prepend_old_label,prepend_new_label,prepend_old,prepend_zero]
      using he
  · intro j hj
    obtain ⟨i,rfl⟩ := A.σ.surjective j
    have he := ha.2.2 (Fin.lt_succAbove_iff_le_castSucc k i |>.mpr
      (le_of_not_gt (fun hl ↦ hj ((A.labels_before i k).mpr hl)))).le
    rw [passage_radius,sub_nonneg]
    simpa only [Function.comp_apply,ν,prepend_old_label,prepend_new_label,prepend_old,prepend_zero]
      using he

end Order
end Upq.Angular
