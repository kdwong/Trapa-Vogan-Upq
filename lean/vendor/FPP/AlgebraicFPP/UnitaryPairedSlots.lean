import AlgebraicFPP.UnitaryPairedAxes
import AlgebraicFPP.Symplectic.SplitGramInvolution

/-! Pairs of opposite slots in the actual unitary block datum. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)

/-- The positive member of a pair of slots, in the given order. -/
def front (i : Fin (r)) : Fin (m) := ⟨i.val,by omega⟩

/-- In the ordered split Cartan, the coordinates of each exponent
and its negative are opposite about the middle of the block. -/
def paired : PairedAxes (Fin (r)) (I) where
  first := ⟨fun i ↦ o.symm ⟨k,front d k i⟩,by
    intro i j he
    have e := congrArg (fun t : d.SplitSlot ↦ t.2.val) (o.symm.injective he)
    exact Fin.ext e⟩
  last := ⟨fun i ↦ o.symm ⟨k,(front d k i).rev⟩,by
    intro i j he
    have e := congrArg (fun t : d.SplitSlot ↦ t.2.rev.val) (o.symm.injective he)
    change (front d k i).rev.rev.val = (front d k j).rev.rev.val at e
    rw [Fin.rev_rev,Fin.rev_rev] at e
    exact Fin.ext e⟩
  separate := by
    intro i j he
    have e := congrArg (fun t : d.SplitSlot ↦ t.2.val) (o.symm.injective he)
    change i.val = (front d k j).rev.val at e
    rw [Fin.val_rev] at e
    change i.val = (m) - (j.val + 1) at e
    omega

local notation "a" => paired d o k

theorem order_first (i : Fin (r)) : o ((a).first i) = ⟨k,front d k i⟩ :=
  o.apply_symm_apply _

theorem order_last (i : Fin (r)) : o ((a).last i) = ⟨k,(front d k i).rev⟩ :=
  o.apply_symm_apply _

theorem mirror_first (i : Fin (r)) :
    d.mirror o ((a).first i) = (a).last i := by
  apply o.injective
  rw [d.order_mirror,order_first,order_last]
  rfl

theorem mirror_last (i : Fin (r)) :
    d.mirror o ((a).last i) = (a).first i := by
  rw [← mirror_first,d.mirror_involutive o]

theorem balanced (hd : d.IsValid) (hk : (d.block k).IsParallelogram) :
    (d.block k).topSize = (d.block k).bottomSize := by
  have h := (hd.1 k).2.1
  rcases hk with h'|h' <;> rw [h'] at h <;> exact h

theorem paired_exhaust (hb : (d.block k).topSize = (d.block k).bottomSize)
    (x : I) (hx : (o x).1 = k) :
    ∃ i, x = (a).first i ∨ x = (a).last i := by
  obtain ⟨⟨l,y⟩,rfl⟩ := o.symm.surjective x
  rw [o.apply_symm_apply] at hx
  change l = k at hx
  subst l
  by_cases h : y.val < (r)
  · exact ⟨⟨y.val,h⟩,Or.inl rfl⟩
  have hy : y.rev.val < (r) := by rw [Fin.val_rev]; omega
  refine ⟨⟨y.rev.val,hy⟩,Or.inr ?_⟩
  apply o.injective
  rw [o.apply_symm_apply,order_last]
  change (⟨k,y⟩ : d.SplitSlot) = ⟨k,y.rev.rev⟩
  rw [Fin.rev_rev]

end UnitaryDeterminant

end ClassicalFPP
