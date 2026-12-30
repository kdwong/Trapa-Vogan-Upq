import Upq.SubCouplingBound
import Upq.PairedGenerated

/-! # Vectors with dual index among the remaining coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
abbrev oldDual := M.contragredient.subrank S.old
abbrev headDual := M.contragredient.subrank S.head

def oldIndex (x : M.paired.V) : Prop :=
  ∀ i k, M.component (S.head i) (M.contragredient.component k x) = 0

def tailIndex (q : (S.oldDual M).Bundle) : Prop :=
  ∀ i j, M.component (S.head i) ((S.oldDual M).component j q) = 0

variable {M} {q : (S.oldDual M).Bundle} {x : M.paired.V}

theorem tail_old (hx : S.oldIndex M x) :
    S.tailIndex M (M.contragredient.restrictBundle S.old x) :=
  fun i j ↦ hx i (S.old j)

theorem tail_couple (hq : S.tailIndex M q) (h : ℝ) :
    S.tailIndex M (M.subCoupling S.old h q) := by
  intro i j
  change M.component _ ((M.contragredient.subrank S.old).component _ _) = 0
  rw [subCoupling_apply,map_sub,map_smul,subCup_apply,map_sub,map_smul,
    hq,insert_apply,if_neg (S.ne i j).symm,smul_zero,sub_zero]

theorem cap_split (hx : S.oldIndex M x) :
    M.cap x = M.subCap S.old (M.contragredient.restrictBundle S.old x) := by
  rw [cap_apply,S.sum]
  have he : (∑ i, M.component (S.head i) (M.contragredient.component (S.head i) x)) = 0 :=
    sum_eq_zero fun i _ ↦ hx i _
  rw [he,zero_add,subCap_apply]
  rfl

theorem couple_tail (hx : S.oldIndex M x) (h : ℝ) :
    M.contragredient.restrictBundle S.old (coupling M h x) =
      M.subCoupling S.old h (M.contragredient.restrictBundle S.old x) := by
  rw [coupling_apply,map_sub,map_smul,Space.tracePair,comp_apply,restrict_cup,
    S.cap_split hx,subCoupling_apply]

theorem couple_head (hx : S.oldIndex M x) (h : ℝ) :
    M.contragredient.restrictBundle S.head (coupling M h x) =
      (h:ℂ) • M.contragredient.restrictBundle S.head x -
      M.subCup S.head (M.subCap S.old (M.contragredient.restrictBundle S.old x)) := by
  rw [coupling_apply,map_sub,map_smul,Space.tracePair,comp_apply,restrict_cup,S.cap_split hx]

end FrontSplit
end Upq.Angular.Order
