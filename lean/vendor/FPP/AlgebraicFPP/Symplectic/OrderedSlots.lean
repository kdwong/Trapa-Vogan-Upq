import ClassicalFPP.UnitaryBlockInduction
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex

/-! Order the split slots by increasing block and in reverse order
inside a block. The corresponding lower Borel is contained in the
block parabolic and projects onto its upper triangular Levi Borel. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

structure LowerOrder where
  slot : Fin (p + q) ≃ d.SplitSlot
  lt_iff : ∀ i j, i < j ↔ (slot i).1 < (slot j).1 ∨
    (slot i).1 = (slot j).1 ∧ (slot j).2.val < (slot i).2.val

def lowerOrder (e : Fin (p + q) ≃ d.SplitSlot) : d.LowerOrder := by
  let f : d.SplitSlot → Fin d.length ×ₗ ℕᵒᵈ :=
    fun a ↦ toLex (a.1,OrderDual.toDual a.2.val)
  have hi : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    have hij : i = j := congrArg (fun z ↦ (ofLex z).1) h
    subst j
    have huv : u.val = v.val := congrArg (fun z : Fin d.length ×ₗ ℕᵒᵈ ↦ OrderDual.ofDual (ofLex z).2) h
    rw [Fin.ext huv]
  letI : LinearOrder d.SplitSlot := LinearOrder.lift' f hi
  let E := monoEquivOfFin d.SplitSlot ((Fintype.card_congr e.symm).trans (Fintype.card_fin _))
  refine ⟨E.toEquiv,fun i j ↦ ?_⟩
  have h : i < j ↔ f (E i) < f (E j) := E.lt_iff_lt.symm
  exact h.trans Prod.Lex.toLex_lt_toLex

namespace LowerOrder

variable {d} (r : d.LowerOrder)

theorem mono (i j : Fin (p + q)) (h : (r.slot i).1 < (r.slot j).1) : i < j :=
  (r.lt_iff i j).mpr (.inl h)

theorem within (i j : Fin (p + q)) (h : (r.slot i).1 = (r.slot j).1)
    (hl : (r.slot j).2.val < (r.slot i).2.val) : i < j :=
  (r.lt_iff i j).mpr (.inr ⟨h,hl⟩)

end LowerOrder
end ClassicalFPP.UnitaryBlockDatum
