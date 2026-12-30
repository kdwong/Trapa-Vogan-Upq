import Upq.Aq.StageShape

/-! # The order preserving contraction of a consecutive segment -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {A B I J U V : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
namespace Nest
open Finset Rows
namespace Segment
variable (T : Segment p q)

theorem fine_length : T.fine.length = T.pre.length + T.seq.length + T.post.length := by
  simp only [fine,List.length_append]

theorem coarse_length : T.coarse.length = T.pre.length + 1 + T.post.length := by
  simp only [coarse,List.length_append,List.length_cons,List.length_nil]

theorem inner_length : T.inner.length = T.seq.length := by simp [inner,shift]

def contract (i : Fin T.fine.length) : Fin T.coarse.length :=
  ⟨if i.val < T.pre.length then i.val else
    if i.val < T.pre.length + T.seq.length then T.pre.length else i.val + 1 - T.seq.length, by
      have := i.isLt
      have hlen := T.fine_length
      rw [T.coarse_length]
      split_ifs <;> omega⟩

def outer (k : Fin T.coarse.length) (h : k ≠ T.mid) : Fin T.fine.length :=
  ⟨if k.val < T.pre.length then k.val else k.val - 1 + T.seq.length, by
    have := k.isLt
    have hlen := T.coarse_length
    rw [T.fine_length]
    have hn : k.val ≠ T.pre.length := fun he ↦ h (Fin.ext he)
    split <;> omega⟩

def inc (i : Fin T.inner.length) : Fin T.fine.length :=
  ⟨T.pre.length + i.val,by
    have := i.isLt
    have hlen := T.inner_length
    rw [T.fine_length]
    omega⟩

theorem inj : Function.Injective T.inc := by
  intro i j he
  have := congrArg Fin.val he
  exact Fin.ext (Nat.add_left_cancel this)

theorem same {i j : Fin T.fine.length} (h : T.contract i = T.contract j) :
    i = j ∨ T.contract i = T.mid := by
  simp only [Fin.ext_iff,contract,mid] at h ⊢
  split_ifs at * <;> omega

theorem mono : Monotone T.contract := by
  intro i j h
  simp only [Fin.le_def,contract] at h ⊢
  split_ifs <;> omega

theorem contract_inc (i : Fin T.inner.length) : T.contract (T.inc i) = T.mid := by
  have := i.isLt
  have hlen := T.inner_length
  have he : (T.inc i).val = T.pre.length + i.val := rfl
  simp only [Fin.ext_iff,contract,mid]
  split_ifs <;> omega

theorem contract_outer (k : Fin T.coarse.length) (h : k ≠ T.mid) :
    T.contract (T.outer k h) = k := by
  have hn : k.val ≠ T.pre.length := fun he ↦ h (Fin.ext he)
  simp only [Fin.ext_iff,contract,outer]
  split_ifs <;> omega

theorem outer_iff (i : Fin T.fine.length) {k : Fin T.coarse.length} (h : k ≠ T.mid) :
    T.contract i = k ↔ i = T.outer k h := by
  refine ⟨fun he ↦ ?_,fun e ↦ e.symm ▸ T.contract_outer k h⟩
  exact (T.same (he.trans (T.contract_outer k h).symm)).resolve_right (he.symm ▸ h)

theorem exists_inc {i : Fin T.fine.length} (h : T.contract i = T.mid) :
    ∃ l, T.inc l = i := by
  have hh : T.pre.length ≤ i.val ∧ i.val < T.pre.length + T.seq.length := by
    simp only [Fin.ext_iff,contract,mid] at h
    split_ifs at h <;> omega
  refine ⟨⟨i.val - T.pre.length,by rw [T.inner_length]; omega⟩,?_⟩
  exact Fin.ext (Nat.add_sub_of_le hh.1)

/-! ## The characters before and after the contraction -/

theorem outside_block (k : Fin T.coarse.length) (h : k ≠ T.mid) :
    T.fine[T.outer k h] = T.coarse[k] := by
  let i := T.outer k h
  have hf : i.val = if k.val < T.pre.length then k.val else k.val - 1 + T.seq.length := rfl
  have hn : k.val ≠ T.pre.length := fun he ↦ h (Fin.ext he)
  change (T.pre ++ T.seq ++ T.post)[i.val] = (T.pre ++ [T.block] ++ T.post)[k.val]
  by_cases hk : k.val < T.pre.length
  · rw [if_pos hk] at hf
    rw [List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_left (by omega),List.getElem_append_left (by simp; omega),
      List.getElem_append_left hk]
    apply getElem_congr rfl
    exact hf
  rw [if_neg hk] at hf
  rw [List.getElem_append_right (by rw [List.length_append]; omega),
    List.getElem_append_right (by simp; omega)]
  apply getElem_congr rfl
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem outside_rank (k : Fin T.coarse.length) (h : k ≠ T.mid) :
    rank (T.fine.drop ((T.outer k h).val+1)) = rank (T.coarse.drop (k.val+1)) := by
  let i := T.outer k h
  have hf : i.val = if k.val < T.pre.length then k.val else k.val - 1 + T.seq.length := rfl
  have hn : k.val ≠ T.pre.length := fun he ↦ h (Fin.ext he)
  change rank ((T.pre ++ T.seq ++ T.post).drop (i.val+1)) =
    rank ((T.pre ++ [T.block] ++ T.post).drop (k.val+1))
  by_cases hk : k.val < T.pre.length
  · rw [if_pos hk] at hf
    rw [hf,List.drop_append_of_le_length (by rw [List.length_append]; omega),
      List.drop_append_of_le_length hk,List.drop_append_of_le_length (by simp; omega),
      List.drop_append_of_le_length hk]
    simp only [rank_append,T.signature.rank_eq,rank_cons,rank_nil,add_zero]
    rfl
  rw [if_neg hk] at hf
  have hc : (T.pre ++ T.seq).length ≤ i.val+1 := by rw [List.length_append]; omega
  have hd : (T.pre ++ [T.block]).length ≤ k.val+1 := by simp; omega
  rw [List.drop_append,List.drop_eq_nil_of_le hc,List.nil_append,List.drop_append,
    List.drop_eq_nil_of_le hd,List.nil_append]
  congr 2
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem outside_exp (k : Fin T.coarse.length) (h : k ≠ T.mid) :
    exponent T.fine (T.outer k h) = exponent T.coarse k := by
  rw [exponent,exponent,T.outside_block,T.outside_rank]

theorem inside_block (k : Fin T.inner.length) :
    T.inner[k] = (T.fine[T.inc k]).shift (-(rank T.post:ℤ)) := by
  have hi : k.val < T.seq.length := lt_of_lt_of_eq k.isLt T.inner_length
  change (T.seq.map (Column.shift (-(rank T.post : ℤ))))[k.val]'(by simpa using hi) =
    ((T.pre ++ T.seq ++ T.post)[T.pre.length+k.val]'(by simp only [List.length_append]; omega)).shift (-(rank T.post:ℤ))
  rw [List.getElem_append_left (by rw [List.length_append]; omega),
    List.getElem_append_right (by omega),List.getElem_map]
  congr 1
  apply getElem_congr rfl
  omega

theorem inside_exp (k : Fin T.inner.length) :
    exponent T.fine (T.inc k) = exponent T.inner k := by
  obtain ⟨j,l,hj,hl,he⟩ := restored_segment (J := T.inner) (B := T.seq) (C := T.post)
    rfl rfl T.pre k.val (lt_of_lt_of_eq k.isLt T.inner_length)
  have h₁ : j = T.inc k := Fin.ext hj
  have h₂ : l = k := Fin.ext hl
  exact h₁ ▸ h₂ ▸ he

section
variable {T} {O : Layout T.coarse r s} (u : Within O T.mid p q)
  {F : Assignment T.fine r s} {L : Assignment T.inner p q}

/-! ## Counts before and after refining a block -/

/-- Each slot contracts to its coarse block. Along the distinguished
embedding one recovers the ordered subdivision of that block. -/
structure Agrees (u : Within O T.mid p q) (F : Assignment T.fine r s)
    (L : Assignment T.inner p q) : Prop where
  contracted : ∀ j, T.contract (F j) = O.block j
  expanded : ∀ i, F (u.idx i) = T.inc (L i)

theorem coarse_counts {T : Segment p q} (D : Layout T.fine r s)
    (hc : Signature T.coarse r s) : Counts (T.contract ∘ D.block) := by
  apply counts_of_others hc T.mid
  intro k h b
  have he : selected (T.contract ∘ D.block) k b = selected D.block (T.outer k h) b := by
    ext j
    simp only [selected,mem_filter,Function.comp_apply,T.outer_iff _ h]
  rw [he,counts D,T.outside_block]

namespace Agrees
variable {u} (h : Agrees u F L)

include h in
theorem middle (j) : j ∈ Set.range u.idx ↔ T.contract (F j) = T.mid := by
  rw [h.contracted,u.range]

include h in
theorem card_eq (k : Fin T.inner.length) (b : Bool) :
    (selected L k b).card = (selected F (T.inc k) b).card := by
  apply card_bij (fun i _ ↦ u.idx i)
  · intro i hi
    obtain ⟨_,hr,hk⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(u.rows i).trans hr,(h.expanded i).trans (congrArg _ hk)⟩
  · exact fun _ _ _ _ he ↦ u.idx.injective he
  intro j hj
  obtain ⟨_,hr,hk⟩ := mem_filter.mp hj
  obtain ⟨i,rfl⟩ := (h.middle j).mpr (hk ▸ T.contract_inc k)
  rw [h.expanded] at hk
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(u.rows i).symm.trans hr,T.inj hk⟩,rfl⟩

include h in
theorem inner_counts (hc : Counts F) : Counts L := by
  intro k b
  rw [h.card_eq,hc,T.inside_block]
  rfl

include h in
theorem fine_counts (hc : Counts L) : Counts F := by
  intro i b
  by_cases he : T.contract i = T.mid
  · obtain ⟨k,rfl⟩ := T.exists_inc he
    rw [← h.card_eq,hc,T.inside_block]
    rfl
  have he' := (T.outer_iff i he).mp rfl
  have hs : selected F i b = selected O.block (T.contract i) b := by
    ext j
    simp only [selected,mem_filter,← h.contracted,T.outer_iff _ he,← he']
  rw [hs,counts O]
  exact congrArg (entry b) ((congrArg T.fine.get he').trans (T.outside_block _ he)).symm

end Agrees

/-! ## Compatible block coordinates in both directions of transitivity -/

theorem align (D : Layout T.fine r s) (hc : Signature T.coarse r s) :
    ∃ (O : Layout T.coarse r s) (u : Within O T.mid p q) (L : Layout T.inner p q),
      Agrees u D.block L.block := by
  let O := (coarse_counts D hc).layout
  have he (j) : T.contract (D.block j) = O.block j :=
    congrFun (coarse_counts D hc).layout_eq.symm j
  obtain ⟨u⟩ := T.has_middle O
  choose L hl using fun i ↦ T.exists_inc ((he _).trans (u.member i))
  have h : Agrees u D.block L := ⟨he,fun _ ↦ (hl _).symm⟩
  have hg := h.inner_counts (counts D)
  exact ⟨O,u,hg.layout,by rw [hg.layout_eq]; exact h⟩

theorem refine_one (g : Assignment T.inner p q) (j : Slots r s) :
    ∃ a, T.contract a = O.block j ∧ ∀ i, u.idx i = j → a = T.inc (g i) := by
  by_cases hj : O.block j = T.mid
  · obtain ⟨i,rfl⟩ := (u.range j).mpr hj
    refine ⟨T.inc (g i),(T.contract_inc _).trans hj.symm,?_⟩
    intro k hk
    rw [u.idx.injective hk]
  refine ⟨_,T.contract_outer _ hj,fun i hi ↦ ?_⟩
  exact False.elim (hj ((u.range _).mp ⟨_,hi⟩))

theorem refine_layout (d : Layout T.inner p q) :
    ∃ F : Layout T.fine r s, Agrees u F.block d.block := by
  choose g hg hk using refine_one u d.block
  have h : Agrees u g d.block := ⟨hg,fun i ↦ hk _ i rfl⟩
  have hf := h.fine_counts (counts d)
  exact ⟨hf.layout,by rw [hf.layout_eq]; exact h⟩
end

end Segment
end Nest
end Upq.Aq

end
