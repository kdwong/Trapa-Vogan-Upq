import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisRadicalTrace
import AlgebraicFPP.UnitaryDefiniteChange

/-! The trace weight of a block on the nilradical. -/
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


theorem block_count (hd : d.IsValid) (P : Fin d.length → Prop) [DecidablePred P] :
    (∑ i, if P (d.coordinateBlock i) then (1 : ℂ) else 0) =
      ∑ k, if P k then ((d.block k).topSize : ℂ) + (d.block k).bottomSize else 0 := by
  have count {n : ℕ} (f : Fin n → Fin d.length) (s : Fin d.length → ℕ)
      (h : ∀ k, (univ.filter (fun j ↦ f j = k)).card = s k) :
      (∑ j, if P (f j) then (1 : ℂ) else 0) = ∑ k, if P k then (s k : ℂ) else 0 := by
    rw [← Finset.sum_fiberwise' univ f (fun k ↦ if P k then (1 : ℂ) else 0)]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_const,h]
    split <;> simp
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)),Fintype.sum_sum_type]
  have e (k) : (if P k then ((d.block k).topSize : ℂ) + (d.block k).bottomSize else 0) =
      (if P k then ((d.block k).topSize : ℂ) else 0) +
      (if P k then ((d.block k).bottomSize : ℂ) else 0) := by split <;> simp
  simp only [e,sum_add_distrib]
  simpa only [coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] using
    congrArg₂ (· + ·)
      (count d.topBlock (fun k ↦ (d.block k).topSize) hd.2.2.1)
      (count d.bottomBlock (fun k ↦ (d.block k).bottomSize) hd.2.2.2.1)

theorem rhoRadical_count (hd : d.IsValid) (k : Fin d.length) :
    2 * (d.rhoRadical k : ℂ) =
      (∑ i, if d.coordinateBlock i < k then (1 : ℂ) else 0) -
      ∑ i, if k < d.coordinateBlock i then (1 : ℂ) else 0 := by
  rw [d.block_count hd (fun i ↦ i < k),d.block_count hd (fun i ↦ k < i),rhoRadical]
  have hh (b : Prop) [Decidable b] (x : ℝ) :
      ((if b then x else 0 : ℝ) : ℂ) = if b then (x : ℂ) else 0 := by split <;> simp
  push_cast [hh]
  ring

theorem radicalSum_eq (hd : d.IsValid) (b : (I) → ℂ) :
    d.radicalSum b = ∑ i, 2 * (d.rhoRadical (d.coordinateBlock i) : ℂ) * b i := by
  simp only [d.rhoRadical_count hd,sub_mul,sum_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [sum_comm (f := fun i j ↦ if d.coordinateBlock i < d.coordinateBlock j then b i else 0)]
  unfold radicalSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by split <;> simp

end UnitaryBlockDatum

end ClassicalFPP
