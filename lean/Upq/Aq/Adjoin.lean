import Upq.Aq.LowRow

/-! # The auxiliary row for an earlier reverse interval -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}


theorem greatest_pair (he : Extreme u D) :
    positive (u ::ₘ D) ↔ positive D ∧ polynomial D (u.v+1) := by
  have ins : oneSigns.Insert := insert_of_sufficiency strict_insertion
  have del : oneSigns.DeleteExtreme := delete_extreme
  exact ⟨fun hp ↦ ⟨del he hp,(ins he (del he hp)).mp hp⟩,
    fun h ↦ (ins he h.1).mpr h.2⟩

theorem Low.pair_iff (h : Low u D) (hz : u.u = z+1) :
    positive (u ::ₘ D) ↔ positive D ∧ polynomial (dual D) (-z) := by
  rw [← dual_positive,dual_cons,greatest_pair h.extreme,dual_positive]
  rw [show u.dual.v+1 = -z by change -u.u+1 = -z; omega]

def Joined (D : Rows) (t : ℤ) (d : Band) :=
  ∃ u : Angular.Row, u.u = d.hi+1 ∧ Low u D ∧
    positive (u ::ₘ D) ∧ polynomial (u ::ₘ D) t

/-- Lemma 28.4. -/
theorem Reverse.join (h : Reverse D c) (hd : Reverse D d)
    (hc : Higher c d) (hs : ExteriorSigns) (hp : positive D) : Joined D c.lo d := by
  obtain ⟨u,hu,_,hl⟩ := low_exists D (d.hi+1) d.lo
  have hi : positive (u ::ₘ D) := (hl.pair_iff hu).mpr ⟨hp,hd.1⟩
  have hlt : u.u < c.hi := by have := hc.2; omega
  have hr : Reverse (u ::ₘ D) c := by
    refine ⟨?_,hl.reverse h.2 hlt⟩
    rw [dual_cons]
    have out : oneSigns.Outside := Opposition.outside
    have hh : positive (u.dual ::ₘ dual D) := by
      rw [← dual_cons,dual_positive]
      exact hi
    have hx : -c.hi ≤ u.dual.v := neg_le_neg hlt.le
    intro n A ha
    exact out ((dual_positive D).mpr hp) hh (.inl hx) h.1 A ha
  exact ⟨u,hu,hl,hi,hr.start hs hi⟩

/-- One step of Lemma 28.5. The very same auxiliary row works at
the next step. -/
theorem Joined.persist (h : Joined D c.lo d) (hs : ExteriorSigns) (hp : positive D)
    (hf : Forward D c) (hd : Reverse D d) (hc : Above c d)
    (hm : Step D c.lo c.hi S) : Joined S (c.lo+1) d ∧ Reverse S d := by
  obtain ⟨u,hu,hl,hi,ht⟩ := h
  have hh : u.u ≤ c.hi := by have := hc.2; omega
  have he := hs hi ht c.ok (hl.forward hm hh)
  have h' := hl.shift hm
  exact ⟨⟨u,hu,h',he.1,he.2.1⟩,((h'.pair_iff hu).mp he.1).2,
    hm.preserve hd.2 hc.1 hc.2 (hf.across hp) (hd.across hp)⟩

theorem Extreme.adjoin (he : Extreme u D) (hp : positive (u ::ₘ D))
    (hd : Reverse (u ::ₘ D) d) (hh : d.hi < u.u) :
    Joined D (u.v+1) d ∧ polynomial (dual D) (-d.hi) := by
  obtain ⟨v,hv,hv',hl⟩ := low_exists (u ::ₘ D) (d.hi+1) u.v
  have hi : positive (v ::ₘ u ::ₘ D) := (hl.pair_iff hv).mpr ⟨hp,hd.1⟩
  have hl' : Low v D := ⟨fun _ hm ↦ hl.bottom _ (mem_cons_of_mem hm),
    fun _ hm ↦ hl.angle _ (mem_cons_of_mem hm)⟩
  rw [cons_swap] at hi
  have he' := he.cons (y := v) (by omega) (hl.angle _ (mem_cons_self _ _)).le
  obtain ⟨hp',ht⟩ := (greatest_pair he').mp hi
  exact ⟨⟨v,hv,hl',hp',ht⟩,((hl'.pair_iff hv).mp hp').2⟩

end Upq.Aq
