import AlgebraicFPP.Symplectic.OrderedSlots
import Mathlib.Order.Interval.Finset.Fin

/-! The half-sum on the opposite matrix Borel, split into the
parabolic contribution and the Levi contribution. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

private def cmpWeight {m : ℕ} (i j : Fin m) : ℝ :=
  (if j < i then 1 else 0) - (if i < j then 1 else 0)

private theorem cmpWeight_sum {m : ℕ} (i : Fin m) :
    ∑ j, cmpWeight i j = 2 * i.val + 1 - m := by
  have h₁ : Finset.univ.filter (fun j ↦ j < i) = Finset.Iio i := by ext; simp
  have h₂ : Finset.univ.filter (fun j ↦ i < j) = Finset.Ioi i := by ext; simp
  unfold cmpWeight
  rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter,h₁,h₂]
  simp only [Finset.sum_const,Fin.card_Iio,Fin.card_Ioi,nsmul_eq_mul,mul_one]
  rw [Nat.cast_sub (by omega : i.val ≤ m - 1),Nat.cast_sub (show 1 ≤ m from Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))]
  push_cast
  ring

namespace LowerOrder
variable {d}

private def blockDifference (a b : d.SplitSlot) : ℝ :=
  (if b.1 < a.1 ∨ b.1 = a.1 ∧ a.2.val < b.2.val then 1 else 0) -
    (if a.1 < b.1 ∨ a.1 = b.1 ∧ b.2.val < a.2.val then 1 else 0)

private theorem same_block (a : d.SplitSlot) (k : Fin d.length) :
    (∑ j : Fin ((d.block k).topSize + (d.block k).bottomSize), blockDifference a ⟨k,j⟩) =
      (if k < a.1 then ((d.block k).topSize + (d.block k).bottomSize : ℝ) else 0) -
      (if a.1 < k then ((d.block k).topSize + (d.block k).bottomSize : ℝ) else 0) +
      (if a.1 = k then 2 * d.splitRho a else 0) := by
  obtain ⟨u,v⟩ := a
  rcases lt_trichotomy k u with h | h | h
  · simp [blockDifference,h,h.ne,h.ne',not_lt.mpr h.le]
  · subst k
    simp only [lt_self_iff_false,if_false,if_true,sub_self,zero_add]
    have e (w : Fin ((d.block u).topSize + (d.block u).bottomSize)) :
        blockDifference (d := d) ⟨u,v⟩ ⟨u,w⟩ = -cmpWeight v w := by
      simp only [blockDifference,cmpWeight,lt_self_iff_false,false_or,true_and,Fin.lt_def,
        neg_sub]
    simp only [e,Finset.sum_neg_distrib,cmpWeight_sum,splitRho]
    ring
  · simp [blockDifference,h,h.ne,h.ne',not_lt.mpr h.le]

theorem rho (r : d.LowerOrder) (i : Fin (p + q)) :
    d.rhoRadical (r.slot i).1 + d.splitRho (r.slot i) =
      -(((p + q : ℕ) : ℝ) - 1 - 2 * i.val) / 2 := by
  have hs : (∑ j, cmpWeight i j) = ∑ b : d.SplitSlot, blockDifference (r.slot i) b := by
    refine Eq.trans ?_ (r.slot.sum_comp (blockDifference (r.slot i)))
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [cmpWeight,blockDifference,r.lt_iff]
  rw [cmpWeight_sum,Fintype.sum_sigma] at hs
  simp only [same_block,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,if_true] at hs
  unfold rhoRadical
  linarith

end LowerOrder
end ClassicalFPP.UnitaryBlockDatum
