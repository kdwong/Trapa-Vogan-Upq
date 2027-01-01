import Upq.Aq.BlockOrientation

/-! # Recovery of the Langlands parameter, with repeated and zero exponents -/

noncomputable section
open ClassicalFPP
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q : ℕ} {D E : Blocks} {b c : UnitaryBlock}

open Multiset

private theorem isolate {α : Type} (F : UnitaryBlock → Multiset α) (key : α → ℤ)
    (hk : ∀ a, ∀ x ∈ F a, key x = a.twiceContent)
    (hd : (D.map UnitaryBlock.twiceContent).Nodup) (hb : b ∈ D) :
    (D.bind F).filter (fun x ↦ key x = b.twiceContent) = F b := by
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hb
  rw [map_cons,nodup_cons] at hd
  have hz : (R.bind F).filter (fun x ↦ key x = b.twiceContent) = 0 := by
    apply filter_eq_nil.mpr
    intro x hx e
    obtain ⟨a,ha,hx⟩ := mem_bind.mp hx
    exact hd.1 (mem_map.mpr ⟨a,ha,(hk a x hx).symm.trans e⟩)
  rw [cons_bind,filter_add,hz,add_zero,filter_eq_self.mpr (hk b)]

private theorem split_content (a : UnitaryBlock) :
    ∀ x ∈ expanding a, x.1 = a.twiceContent := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := mem_map.mp hx
  rfl

private theorem residual_content (a : UnitaryBlock) :
    ∀ x ∈ temperedPart a, x.twiceContent = a.twiceContent := by
  intro x hx
  rw [temperedPart] at hx
  split at hx
  · obtain rfl := mem_singleton.mp hx
    rfl
  exact False.elim (notMem_zero _ hx)

private theorem recorded (hd : D.Valid p q) (k : ℤ) :
    k ∈ D.map UnitaryBlock.twiceContent ↔
      k ∈ D.positive.map Prod.fst ∨ k ∈ D.tempered.map UnitaryBlock.twiceContent := by
  simp only [positive,tempered,mem_map,mem_bind]
  constructor
  · rintro ⟨b,hb,rfl⟩
    by_cases ht : temperedPart b = 0
    · obtain ⟨he,hp⟩ := vanishes_iff.mp ht
      have hn := (hd.2.2.2 b hb).1.1
      let i : Fin (min b.topSize b.bottomSize) := ⟨0,by omega⟩
      have hi : (b.twiceContent,b.exponent i) ∈ expanding b :=
        Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hp i⟩),rfl⟩
      exact .inl ⟨_,⟨b,hb,hi⟩,rfl⟩
    obtain ⟨x,hx⟩ := exists_mem_of_ne_zero ht
    exact .inr ⟨x,⟨b,hb,hx⟩,residual_content b x hx⟩
  rintro (⟨x,⟨a,ha,hx⟩,rfl⟩|⟨x,⟨a,ha,hx⟩,rfl⟩)
  · exact ⟨a,ha,(split_content a x hx).symm⟩
  exact ⟨a,ha,(residual_content a x hx).symm⟩

theorem recover_parameters (hd : D.Valid p q) (he : E.Valid p q)
    (hp : D.positive = E.positive) (ht : D.tempered = E.tempered) :
    Multiset.Rel SameParameter D E := by
  have hc : D.map UnitaryBlock.twiceContent = E.map UnitaryBlock.twiceContent := by
    have hr (k : ℤ) : k ∈ D.map UnitaryBlock.twiceContent ↔ k ∈ E.map UnitaryBlock.twiceContent := by
      rw [recorded hd,recorded he,hp,ht]
    exact le_antisymm ((le_iff_subset hd.2.2.1).mpr fun k ↦ (hr k).mp)
      ((le_iff_subset he.2.2.1).mpr fun k ↦ (hr k).mpr)
  apply (rel_map.mp (rel_eq.mpr hc)).mono
  intro b hb c hce h
  obtain ⟨vb,db⟩ := hd.2.2.2 b hb
  obtain ⟨vc,dc⟩ := he.2.2.2 c hce
  refine same_of_data (N := p+q) vb vc (by simpa [Parity,add_assoc] using db)
    (by simpa [Parity,add_assoc] using dc) h ?_ ?_
  · rw [← isolate expanding Prod.fst split_content hd.2.2.1 hb,
      ← isolate expanding Prod.fst split_content he.2.2.1 hce,h,
      show D.bind expanding = E.bind expanding from hp]
  rw [← isolate temperedPart UnitaryBlock.twiceContent residual_content hd.2.2.1 hb,
    ← isolate temperedPart UnitaryBlock.twiceContent residual_content he.2.2.1 hce,h,
    show D.bind temperedPart = E.bind temperedPart from ht]

theorem parameter_iff (hd : D.Valid p q) (he : E.Valid p q) :
    Multiset.Rel SameParameter D E ↔ D.positive = E.positive ∧ D.tempered = E.tempered := by
  refine ⟨fun h ↦ ?_,fun h ↦ recover_parameters hd he h.1 h.2⟩
  have hm := h.mono (p := fun a b ↦ expanding a = expanding b ∧ temperedPart a = temperedPart b)
    (fun a ha _ _ e ↦ e.data (hd.2.2.2 a ha).1)
  exact ⟨rel_eq.mp (rel_bind (fun _ _ h ↦ rel_eq.mpr h.1) hm),
    rel_eq.mp (rel_bind (fun _ _ h ↦ rel_eq.mpr h.2) hm)⟩

end Upq.Aq.Blocks

end
