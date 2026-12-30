import Upq.Aq.Preserve

/-! # Deleting an extreme row in Lemma 28.6 -/

namespace Upq.Angular
open Multiset
variable {D R S W : Rows} {a b c t x y z : ℤ} {u v : Row} {r s : ℕ}


theorem Reach.mono (h : Reach D t x) (he : D ≤ R) : Reach R t x := by
  obtain ⟨S,hs,hS⟩ := h
  exact ⟨_,hs.trans he,hS⟩

theorem Reach.shorten (h : Reach D t x) (he : t ≤ a) (ha : a ≤ x+1) :
    Reach D a x := by
  simpa using (h.inverse.truncate (a := -a) (by omega) (by omega)).inverse

theorem Run.greatest (h : Run R t x) (hle : R ≤ u ::ₘ D) (hu : Extreme u D) :
    AtMost (u.u+t) R := by
  cases h with
  | nil => simp [AtMost]
  | @step W c t x hc hW =>
    have hm := mem_of_le hle (mem_cons_self _ _)
    have h₁ : (slot c t).u ≤ u.u := by
      rcases mem_cons.mp hm with he|he
      · exact le_of_eq (congrArg Row.u he)
      · exact hu.1 _ he
    change max t (c-t) ≤ u.u at h₁
    have h₂ := atMost_cons.mpr ⟨(slot_γ c t).le,hc⟩
    exact fun _ hv ↦ (h₂ _ hv).trans (by omega)

theorem Reach.first_deleted (h : Reach (u ::ₘ D) t x) (hu : Extreme u D) (ht : t < u.v) :
    Reach D t x := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨_,le_delete_row hr (fun hm ↦ ?_),hR⟩
  have he := hR.greatest hr hu _ hm
  unfold Row.γ at he
  omega

theorem Reach.tail_after_delete (h : Reach (u ::ₘ D) t x) (hu : Extreme u D)
    (ht : t ≤ u.v) (hx : t ≤ x) : Reach D (t+1) x := by
  obtain ⟨R,hr,hR⟩ := h
  have hg := hR.greatest hr hu
  cases hR with
  | nil => omega
  | @step V b t x hb hh =>
    refine ⟨V,?_,hh⟩
    by_cases he : slot b t = u
    · rw [he,cons_le_cons_iff] at hr
      exact hr
    apply le_delete_row ((le_cons_self V _).trans hr)
    intro hm
    have h₁ := (atMost_cons.mp hg).1
    rw [slot_γ] at h₁
    have h₂ := hb _ hm
    have hv := u.valid
    unfold Row.γ at h₂
    apply he
    ext <;> simp [slot,pair] <;> omega

theorem ReverseExtent.delete (h : ReverseExtent (u ::ₘ D) y z) (hu : Extreme u D)
    (hy : y ≤ u.v) (hz : y ≤ z) :
    ReverseExtent D y z ∨ (u.v = y ∧ ReverseExtent D (y+1) z) := by
  by_cases e : Reach D y z
  · refine .inl (reverse_of_reach e fun he ↦ ?_)
    have := h.earliest (he.mono (le_cons_self D u))
    omega
  · refine .inr ⟨le_antisymm (le_of_not_gt fun ht ↦ e (h.reach.first_deleted hu ht)) hy,
      reverse_of_reach (h.reach.tail_after_delete hu hy hz) ?_⟩
    rwa [add_sub_cancel_right]

theorem Extreme.covers (hu : Extreme u D) (h : Reach (u ::ₘ D) y (z+1))
    (ha : Across (u ::ₘ D) y z) (hy : y ≤ z) : z < u.u ∧ y ≤ u.v := by
  obtain ⟨R,hr,hR⟩ := h.shorten (a := z+1) (by omega) (by omega)
  have hc := hR.bound
  obtain ⟨v,hv⟩ := card_pos_iff_exists_mem.mp (show 0 < R.card by omega)
  have hu' : ∀ v ∈ u ::ₘ D, v.u ≤ u.u := by simpa using hu.1
  have he := hu' _ (mem_of_le hr hv)
  have hm := hR.lower _ hv
  have hn : z < u.u := by omega
  exact ⟨hn,le_of_not_gt (fun e ↦ hn.not_ge (ha _ (mem_cons_self _ _) e))⟩

end Upq.Angular
