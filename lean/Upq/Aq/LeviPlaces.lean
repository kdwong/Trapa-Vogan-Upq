import Upq.Aq.LeviNumerator

/-! # The order within a Levi block and the integral shift -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type} {m n : ℕ} {b : α → Fin m} {k : Fin m}
  {r x : α → ℤ} [Fintype α] [DecidableEq α]

def labels (b : α → Fin m) (i : α) : ℤ := (b i).val

abbrev Slots (b : α → Fin m) (k : Fin m) (n : ℕ) := Fin n ≃ {i // b i = k}


omit [DecidableEq α] in
theorem sorted_slots (hr : chamber (labels b) r r) (k : Fin m) :
    ∃ (n : ℕ) (s : Slots b k n), StrictAnti (fun i ↦ r (s i)) := by
  let n := Fintype.card {i // b i = k}
  let a := (Fintype.equivFin {i // b i = k}).symm
  let σ := Tuple.sort fun i ↦ -r (a i)
  let s := σ.trans a
  refine ⟨n,s,fun i j hij ↦ lt_of_le_of_ne ?_ ?_⟩
  · exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i ↦ -r (a i)) hij.le)
  intro he
  exact hij.ne' (s.injective (Subtype.ext (hr.1
    (Prod.ext (by simp only [labels,(s j).property,(s i).property]) he))))

omit [Fintype α] [DecidableEq α] in
def insertWeight (s : Slots b k n) (μ : Fin n → ℤ) (i : α) : ℤ :=
  if h : b i = k then μ (s.symm ⟨i,h⟩) else 0

variable (s : Slots b k n)

omit [Fintype α] [DecidableEq α] in
theorem insertWeight_apply (μ : Fin n → ℤ) (i) : insertWeight s μ (s i) = μ i := by
  rw [insertWeight,dif_pos (s i).property,s.symm_apply_apply]

def preceding (b : α → Fin m) (k : Fin m) : ℤ :=
  (univ.filter fun i ↦ b i < k).card

theorem shift_at (hs : StrictAnti (fun i ↦ r (s i))) (i : Fin n) :
    chamberShift (labels b) r (s i) = preceding b k + (n:ℤ) - 1 - i.val := by
  let U := univ.filter fun a ↦ b a < k
  let V := univ.filter fun a ↦ b a = k ∧ r a < r (s i)
  have h : Disjoint U V := by
    refine disjoint_left.mpr fun a ha hb ↦ ?_
    exact (mem_filter.mp ha).2.ne (mem_filter.mp hb).2.1
  have hc : V.card = n - 1 - i.val := by
    have he : V.card = (Ioi i).card := by
      symm
      refine card_bij' (fun j _ ↦ (s j).val)
        (fun a ha ↦ s.symm ⟨a,(mem_filter.mp ha).2.1⟩) ?_ ?_ ?_ ?_
      · intro j hj
        exact mem_filter.mpr ⟨mem_univ _,(s j).property,hs (mem_Ioi.mp hj)⟩
      · intro a ha
        rw [mem_Ioi,← hs.lt_iff_gt]
        simpa using (mem_filter.mp ha).2.2
      · intro j _
        exact s.symm_apply_apply j
      · intro a ha
        exact congrArg Subtype.val (s.apply_symm_apply ⟨a,(mem_filter.mp ha).2.1⟩)
    rw [he,Fin.card_Ioi]
  have hu : chamberShift (labels b) r (s i) = ((U ∪ V).card:ℤ) := by
    simp [chamberShift,labels,← filter_or,U,V,(s i).property,Fin.val_inj]
  rw [hu,card_union_of_disjoint h,hc]
  change (((U.card + (n-1-i.val):ℕ):ℤ)) = (U.card:ℤ) + n - 1 - i.val
  omega

theorem dominant (hs : StrictAnti (fun i ↦ r (s i)))
    (hx : chamber (labels b) r x) :
    Antitone (fun i ↦ x (s i) - chamberShift (labels b) r (s i)) := by
  cases n
  · exact fun i ↦ Fin.elim0 i
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  have h := hx.2 (s i.succ) (s i.castSucc)
    (by simp [labels,(s _).property]) (hs Fin.castSucc_lt_succ)
  rw [shift_at s hs,shift_at s hs,Fin.val_succ,Fin.val_castSucc]
  omega

end Upq.Aq.Pf.WeylTensor
end
