import ClassicalFPP.SectionSixBorelCompactWeights
import AlgebraicFPP.Symplectic.DualSlots

/-! Opposite positions within each maximally split block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- The opposite end of an ordered block, with the block number unchanged. -/
def mirrorSlot (i : d.SplitSlot) : d.SplitSlot := ⟨i.1,i.2.rev⟩

variable (o : Fin (p+q) ≃ d.SplitSlot)

abbrev mirror := SectionFour.unitarySplitReflection o

theorem order_mirror (i : Fin (p+q)) : o (d.mirror o i) = d.mirrorSlot (o i) :=
  o.apply_symm_apply _

theorem mirror_involutive : Function.Involutive (d.mirror o) :=
  SectionFour.unitarySplitReflection_involutive o

def mirrorPerm : Equiv.Perm (Fin (p+q)) :=
  (d.mirror_involutive o).toPerm

theorem mirror_lt (i j : Fin (p+q)) (hk : (o i).1 = (o j).1)
    (h : (o j).2.val < (o i).2.val) :
    (o (d.mirror o i)).2.val < (o (d.mirror o j)).2.val := by
  rw [order_mirror,order_mirror]
  dsimp only [mirrorSlot]
  rw [Fin.val_rev,Fin.val_rev]
  have hi := (o i).2.isLt
  have hc : (d.block (o i).1).topSize + (d.block (o i).1).bottomSize =
      (d.block (o j).1).topSize + (d.block (o j).1).bottomSize := by rw [hk]
  omega

end ClassicalFPP.UnitaryBlockDatum
