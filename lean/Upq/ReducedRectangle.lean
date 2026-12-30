import Upq.OldCoordinates

/-! # Cancellation of the identity tensor in the rectangular block -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {q : (S.oldDual M).Bundle} {x : M.paired.V}

def reducedR : (S.oldDual M).Bundle →ₗ[ℂ] (S.headDual M).Bundle :=
  S.R M.contragredient + M.subCup S.head ∘ₗ M.subCap S.old

theorem reducedR_apply (q : (S.oldDual M).Bundle) :
    S.reducedR M q = S.R M.contragredient q + M.subCup S.head (M.subCap S.old q) := rfl

theorem reducedR_component (q : (S.oldDual M).Bundle) (i : Fin g) :
    (S.headDual M).component i (S.reducedR M q) =
      S.contractAt M.contragredient i q + M.insertAt (S.head i) (M.subCap S.old q) := by
  rw [reducedR_apply,map_add]
  rfl

variable {M}
theorem reducedR_zero (hq : S.tailIndex M q) (i k : Fin g) :
    M.component (S.head k) ((S.headDual M).component i (S.reducedR M q)) = 0 := by
  rw [reducedR_component,map_add,contractAt_apply,map_sum,insert_apply]
  by_cases h : S.head i = S.head k
  · rw [if_pos h,subCap_apply,← sum_add_distrib]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [contragredient_apply,if_pos h,hq,map_zero,zero_sub,neg_add_cancel]
  · rw [if_neg h,add_zero]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [contragredient_apply,if_neg h,hq,map_zero,sub_zero]

theorem cancel_head (hx : S.oldIndex M x) (h β : ℝ) (he : h-n=β) :
    (β:ℂ) • M.contragredient.restrictBundle S.head (coupling M h x) -
      S.R M.contragredient (M.contragredient.restrictBundle S.old (coupling M h x)) =
    ((β*h:ℝ):ℂ) • M.contragredient.restrictBundle S.head x -
      S.reducedR M (M.subCoupling S.old h (M.contragredient.restrictBundle S.old x)) := by
  rw [S.couple_tail hx,S.couple_head hx,reducedR_apply,cap_subCoupling,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,he,map_smul,smul_sub,smul_smul,Complex.ofReal_mul]
  abel

end FrontSplit
end Upq.Angular.Order
