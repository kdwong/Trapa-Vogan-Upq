import ClassicalFPP.UnitaryBlockInduction
import ClassicalFPP.SectionThreeUnitaryGaps

/-! Reversal of the inducing blocks, retaining the chosen split flags. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

open private ClassicalFPP.UnitaryBlockDatum.skew_rev from ClassicalFPP.SectionThreeUnitaryGaps

/-- A split coordinate in the dual datum has the same position
inside the block and the opposite block number. -/
def dualSlots : d.dual.SplitSlot ≃ d.SplitSlot :=
  Equiv.sigmaCongrLeft (β := fun k : Fin d.length ↦
    Fin ((d.block k).topSize + (d.block k).bottomSize)) Fin.revPerm

theorem dual_leviContent (k : Fin d.length) :
    d.dual.leviContent k = -d.leviContent k.rev := by
  have rho (j : Fin d.length) : d.dual.rhoRadical j.rev = -d.rhoRadical j := by
    unfold rhoRadical
    rw [← sub_div,← sub_div,← neg_div]
    exact congrArg (· / 2) (ClassicalFPP.UnitaryBlockDatum.skew_rev
      (fun l ↦ (d.block l).topSize + ((d.block l).bottomSize : ℝ)) j)
  have h := rho k.rev
  rw [Fin.rev_rev] at h
  rw [leviContent,leviContent,dual_content,h]
  ring

theorem dualSlot_fst (i : d.SplitSlot) : (d.dualSlots.symm i).1 = i.1.rev := rfl

theorem dualSlot_snd (i : d.SplitSlot) : (d.dualSlots.symm i).2.val = i.2.val := by
  obtain ⟨i,rfl⟩ := d.dualSlots.surjective i
  rw [Equiv.symm_apply_apply]
  rfl

theorem dualSlot_exponent (i : d.SplitSlot) :
    d.dual.splitExponent (d.dualSlots.symm i) = d.splitExponent i := by
  obtain ⟨i,rfl⟩ := d.dualSlots.surjective i
  rw [Equiv.symm_apply_apply]
  rfl

theorem dualSlot_rho (i : d.SplitSlot) :
    d.dual.splitRho (d.dualSlots.symm i) = d.splitRho i := by
  obtain ⟨i,rfl⟩ := d.dualSlots.surjective i
  rw [Equiv.symm_apply_apply]
  rfl

theorem dualSlot_content (i : d.SplitSlot) :
    d.dual.leviContent (d.dualSlots.symm i).1 = -d.leviContent i.1 := by
  rw [dualSlot_fst,dual_leviContent,Fin.rev_rev]

theorem dualGram (o : Fin (p+q) ≃ d.SplitSlot) :
    d.dual.splitGram (o.trans d.dualSlots.symm) = d.splitGram o := by
  ext i j
  simp only [splitGram,Equiv.trans_apply,dualSlot_snd,dualSlot_fst]
  have ht (x : Fin d.length) : (d.dual.block x.rev).topSize = (d.block x).topSize := by
    change (d.block x.rev.rev).topSize = _
    rw [Fin.rev_rev]
  have hb (x : Fin d.length) : (d.dual.block x.rev).bottomSize = (d.block x).bottomSize := by
    change (d.block x.rev.rev).bottomSize = _
    rw [Fin.rev_rev]
  simp only [ht,hb,Fin.rev_injective.eq_iff]

private theorem reversal_count {m n : ℕ} (f : Fin m → Fin n) :
    (Finset.univ.filter fun ij : Fin m × Fin m ↦
      (f ij.2.rev).rev < (f ij.1.rev).rev).card =
    (Finset.univ.filter fun ij : Fin m × Fin m ↦ f ij.2 < f ij.1).card := by
  refine Finset.card_bij (fun ij _ ↦ (ij.2.rev,ij.1.rev)) ?_ ?_ ?_
  · intro ij hij
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_lt_rev] using hij
  · intro x hx y hy h
    exact Prod.ext (Fin.rev_injective (congrArg Prod.snd h))
      (Fin.rev_injective (congrArg Prod.fst h))
  intro ij hij
  refine ⟨(ij.2.rev,ij.1.rev),?_,?_⟩
  · simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_lt_rev,Fin.rev_rev] using hij
  simp

theorem dual_degree : d.dual.inductionDegree = d.inductionDegree :=
  congrArg₂ Nat.add (reversal_count d.topBlock) (reversal_count d.bottomBlock)

end ClassicalFPP.UnitaryBlockDatum
