import AlgebraicFPP.UnitaryDefiniteAxes

/-! Separation of the paired and unpaired definite axes. -/
noncomputable section
open Matrix Finset ClassicalFPP.UnitaryRows
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)

theorem axis_eq_of_point {a b : d.DefiniteAxis}
    (hp : d.axisPoint o a = d.axisPoint o b) (hr : a.2.1 = b.2.1) : a = b := by
  have h : a.1 = b.1 := by
    rw [← (d.order_axis o a).1,hp,(d.order_axis o b).1]
  have e : a.2.2.val = b.2.2.val := by
    rw [← (d.order_axis o a).2,hp,(d.order_axis o b).2]
  obtain ⟨k,r,i⟩ := a
  obtain ⟨l,s,j⟩ := b
  change k = l at h
  change r = s at hr
  subst l s
  rw [show i = j from Fin.ext e]

theorem paired_of_point {a b : d.DefiniteAxis}
    (hp : d.axisPoint o a = d.axisPoint o b) (ha : d.axisPaired a) : d.axisPaired b := by
  have h : a.1 = b.1 := by rw [← (d.order_axis o a).1,hp,(d.order_axis o b).1]
  have e : a.2.2.val = b.2.2.val := by
    rw [← (d.order_axis o a).2,hp,(d.order_axis o b).2]
  unfold axisPaired at ha ⊢
  rwa [← e,← h]

theorem paired_opposite {a b : d.DefiniteAxis} (hp : d.axisPoint o a = d.axisPoint o b)
    (hr : a.2.1 ≠ b.2.1) : d.axisPaired a := by
  have h : a.1 = b.1 := by rw [← (d.order_axis o a).1,hp,(d.order_axis o b).1]
  have e : a.2.2.val = b.2.2.val := by
    rw [← (d.order_axis o a).2,hp,(d.order_axis o b).2]
  have ha := a.2.2.isLt
  have hb := b.2.2.isLt
  change a.2.2.val < blockRowSize a.2.1 (d.block a.1) at ha
  change b.2.2.val < blockRowSize b.2.1 (d.block b.1) at hb
  unfold axisPaired
  rw [← e] at hb
  have hb : a.2.2.val < blockRowSize b.2.1 (d.block a.1) :=
    lt_of_lt_of_eq hb (congrArg (blockRowSize b.2.1) (congrArg d.block h.symm))
  have aux (r s : Bool) (n : ℕ) (H : r ≠ s)
      (h₁ : n < blockRowSize r (d.block a.1)) (h₂ : n < blockRowSize s (d.block a.1)) :
      n < min (d.block a.1).topSize (d.block a.1).bottomSize := by
    cases r <;> cases s <;> simp [blockRowSize] at h₁ h₂ H <;> omega
  exact aux _ _ _ hr ha hb

theorem axis_ne_mirror (hd : d.IsValid) {a : d.DefiniteAxis} (ha : d.axisPaired a)
    (b : d.DefiniteAxis) : d.axisPoint o b ≠ d.mirror o (d.axisPoint o a) := by
  intro he
  have hk : b.1 = a.1 := by rw [← (d.order_axis o b).1,he,(d.reflected_axis o a).1]
  have h₁ := le_trans (d.axis_width hd b).1
    (le_of_eq (congrArg (fun X : UnitaryBlock ↦ X.topSize + X.bottomSize - 1)
      (congrArg d.block hk)))
  have h₂ := (d.axis_width hd a).2.mp ha
  have h₃ := (d.reflected_axis o a).2
  rw [← he,(d.order_axis o b).2] at h₃
  omega

theorem axis_mirror_inj {a b : I} (h : d.mirror o a = d.mirror o b) : a = b :=
  (d.mirror_involutive o a).symm.trans
    ((congrArg (d.mirror o) h).trans (d.mirror_involutive o b))

end UnitaryBlockDatum

end ClassicalFPP
