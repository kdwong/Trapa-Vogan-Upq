import AlgebraicFPP.UnitaryPairedGram
import AlgebraicFPP.UnitarySpectralRows

/-! Definite axes of all blocks, with an additional axis on the longer side. -/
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

/-- The Boolean specifies the top row when it is true. -/
abbrev DefiniteAxis := Σ k : Fin d.length, Σ r : Bool, Fin (blockRowSize r (d.block k))

def axisSign (r : Bool) : ℂ := if r then 1 else -1

theorem axisSign_sq (r : Bool) : axisSign r * axisSign r = 1 := by
  cases r <;> norm_num [axisSign]

theorem axisSign_not (r : Bool) : axisSign (!r) = -axisSign r := by
  cases r <;> simp [axisSign]

theorem axisSign_injective : Function.Injective axisSign := by
  intro i j
  cases i <;> cases j <;> norm_num [axisSign]

def axisPaired (a : d.DefiniteAxis) : Prop :=
  a.2.2.val < min (d.block a.1).topSize (d.block a.1).bottomSize

def axisPoint (a : d.DefiniteAxis) : I :=
  o.symm ⟨a.1,⟨a.2.2.val,by
    have h := a.2.2.isLt
    unfold blockRowSize at h
    split at h <;> omega⟩⟩

theorem order_axis (a : d.DefiniteAxis) :
    (o (d.axisPoint o a)).1 = a.1 ∧ (o (d.axisPoint o a)).2.val = a.2.2.val := by
  rw [axisPoint,o.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem axis_width (hd : d.IsValid) (a : d.DefiniteAxis) :
    2*a.2.2.val ≤ (d.block a.1).topSize + (d.block a.1).bottomSize - 1 ∧
    (d.axisPaired a ↔ 2*a.2.2.val+1 < (d.block a.1).topSize + (d.block a.1).bottomSize) := by
  have hl := (hd.1 a.1).2.1
  have hs := a.2.2.isLt
  unfold axisPaired
  unfold blockRowSize at hs
  cases h : (d.block a.1).shape <;> simp only [h] at hl <;> split at hs <;> omega

theorem reflected_axis (a : d.DefiniteAxis) :
    (o (d.mirror o (d.axisPoint o a))).1 = a.1 ∧
    (o (d.mirror o (d.axisPoint o a))).2.val =
      (d.block a.1).topSize + (d.block a.1).bottomSize - (a.2.2.val+1) := by
  rw [d.order_mirror,axisPoint,o.apply_symm_apply]
  exact ⟨rfl,Fin.val_rev _⟩

/-- The column in the split basis and the corresponding dual row. -/
def axisColumn (a : d.DefiniteAxis) : I → ℂ :=
  Pi.single (d.axisPoint o a) 1 +
    if d.axisPaired a then axisSign a.2.1 • Pi.single (d.mirror o (d.axisPoint o a)) 1 else 0

def axisDual (a : d.DefiniteAxis) : I → ℂ :=
  (if d.axisPaired a then (2 : ℂ)⁻¹ else 1) • d.axisColumn o a

theorem column_support (a : d.DefiniteAxis) (i : I) (hi : (o i).1 ≠ a.1) :
    d.axisColumn o a i = 0 := by
  have h₁ : i ≠ d.axisPoint o a := fun h ↦ hi (by rw [h,(d.order_axis o a).1])
  have h₂ : i ≠ d.mirror o (d.axisPoint o a) := fun h ↦ hi (by rw [h,(d.reflected_axis o a).1])
  rw [axisColumn]
  split <;> simp [h₁,h₂,Pi.single_apply]

end UnitaryBlockDatum

end ClassicalFPP
