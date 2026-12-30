import Upq.AngularPrefix

/-! # Every nonempty strict angular cut ends at a complete block -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
namespace Order

theorem row_mem (ha : A.Presents D) (i) : A.row i ∈ D := by
  rw [← ha.1]
  exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩

theorem cut_initial {L R : Rows} (ha : A.Presents (L+R))
    (hc : Cut L R) (hn : L ≠ 0) :
    ∃ j, BlockEnd A.γ j ∧ A.initial j = L := by
  let S := univ.filter (fun i ↦ A.row i ∈ L)
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hn)
    have hd : x ∈ A.rows := by rw [ha.1]; exact Multiset.mem_add.mpr (.inl hx)
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_max_image S id hs
  have hL := (mem_filter.mp hj).2
  refine ⟨j,?_,?_⟩
  · intro k hk
    rcases Multiset.mem_add.mp (row_mem ha k) with h|h
    · exact False.elim (hk.not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · exact hc _ hL _ h
  have he : S = Iic j := by
    ext k
    rw [mem_Iic]
    refine ⟨fun h ↦ hm k h,fun h ↦ mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases Multiset.mem_add.mp (row_mem ha k) with h'|h'
    · exact h'
    · exact False.elim ((hc _ hL _ h').not_ge (ha.2.1 h))
  have hf : R.filter (fun x ↦ x ∈ L) = 0 := Multiset.filter_eq_nil.mpr
    (fun x hx hx' ↦ lt_irrefl _ (hc _ hx' _ hx))
  have hg : L.filter (fun x ↦ x ∈ L) = L :=
    Multiset.filter_eq_self.mpr (fun _ hx ↦ hx)
  have h := congrArg (Multiset.filter (fun x ↦ x ∈ L)) ha.1
  rw [rows,Multiset.filter_map,Multiset.filter_add,hf,hg,add_zero] at h
  rw [initial,← he,selected]
  exact h

end Order
end Upq.Angular
