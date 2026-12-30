import Upq.Aq.OriginalRank

/-! # Placing a specified interval last among the columns above a cut -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}
variable {t : ℤ}
variable {U V : Columns}

namespace BottomOrder

def score (x y : Band) : ℕ := if x.lo ≤ y.lo then if x = y then 1 else 2 else 0

variable {x : Band}

theorem invert (h : c.Before d) (hs : score x c.band < score x d.band) :
    c.Contains d ∨ d.Contains c := by
  have he (e : x = c.band) : x.lo = c.low := congrArg Band.lo e
  unfold score at hs
  change (if x.lo ≤ c.low then _ else _) < (if x.lo ≤ d.low then _ else _) at hs
  simp only [Column.Before,Column.Contains] at *
  split_ifs at hs <;> first | omega | (have := he (by assumption); omega)

abbrev Ordered (x : Band) := Reorder.Descending (score x)

theorem place (hi : Inside (c :: I)) (ha : Admissible (c :: I)) (hf : Ordered x I) :
    ∃ J, Ordered x J ∧ Admissible J ∧ Reorder (c :: I) J :=
  Reorder.insert (score x) invert hi ha hf

theorem sort (x : Band) (hi : Inside I) (ha : Admissible I) :
    ∃ J, Ordered x J ∧ Admissible J ∧ Reorder I J :=
  Reorder.sort (score x) invert hi ha

end BottomOrder

section
/-! ## Consequences of the leading term and the balance of a cut -/

variable {x : Band}

def ColumnRuns : Prop :=
  ∀ {D I}, Gives D I → ∀ c ∈ I, Reach D c.low c.high

def Balance : Prop :=
  ∀ {D U V c}, Gives D (U ++ c :: V) → Across D c.low c.high →
    (∀ i ∈ U, c.low ≤ i.low) → (∀ i ∈ V, i.high ≤ c.high) → excess U = c.s

theorem no_through {z : ℤ} (h : Reach D c.low c.high)
    (ha : Across D t z) (hl : c.low < t) : c.high ≤ z := by
  by_contra! ht
  obtain ⟨R,hr,hR⟩ := h
  have hu := hR.small (ha.mono hr) hl
  have hd := hR.inverse.small (ha.dual.mono (Multiset.map_le_map hr)) (by omega)
  have hn : R ≠ 0 := by
    intro e
    have h := hR.bound
    rw [e,Multiset.card_zero] at h
    have := c.le_high
    omega
  obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero hn
  have := hu _ hv
  have he := hd v.dual (Multiset.mem_map_of_mem _ hv)
  rw [Angular.Row.dual_γ] at he
  omega

theorem separation (hr : ColumnRuns) (hb : Balance) : Separates := by
  intro D U V c hg hf ha
  obtain ⟨hu,hv,he⟩ := List.pairwise_append.mp hf
  have h₁ (i) (hi : i ∈ U) : c.low ≤ i.low := by
    by_contra! h
    have ht := no_through (c := i) (hr hg i (by simp [hi])) ha h
    have hc := he i hi c (by simp)
    unfold Column.center at hc
    omega
  have h₂ (i) (hi : i ∈ V) : i.high ≤ c.high := by
    have hl := no_through (c := i) (hr hg i (by simp [hi])) ha
    have hc := (List.pairwise_cons.mp hv).1 i hi
    unfold Column.center at hc
    omega
  exact ⟨hg.toSquare,h₁,h₂,hb hg ha h₁ h₂⟩

theorem last_band (h : x ∈ bands I) :
    ∃ U c V, c.band = x ∧ I = U ++ c :: V ∧ x ∉ bands V := by
  induction I with
  | nil => simp at h
  | cons c I ih =>
    by_cases hx : x ∈ bands I
    · obtain ⟨U,d,V,hd,hI,hv⟩ := ih hx
      exact ⟨c :: U,d,V,hd,by rw [hI,List.cons_append],hv⟩
    exact ⟨[],c,I,((List.mem_cons.mp h).resolve_right hx).symm,rfl,hx⟩

theorem bottom_placement (hr : ColumnRuns) (hb : Balance) (hg : Gives D I)
    (hx : x ∈ bands I) (hs : Reverse D x) (hp : Opposition.positive D) :
    ∃ U c V, c.band = x ∧ Reorder I (U ++ c :: V) ∧ Gives D (U ++ c :: V) ∧
      Cut D.card U c V ∧ ∀ d ∈ V, d.high < c.high := by
  obtain ⟨J,hJ,ha,hR⟩ := BottomOrder.sort x hg.inside hg.adm
  obtain ⟨U,c,V,rfl,rfl,hn⟩ := last_band (hR.perm.mem_iff.mp hx)
  have hg' := hg.reorder hR ha
  have hh : Across D c.low c.high := hs.across hp
  obtain ⟨_,hv,he⟩ := List.pairwise_append.mp hJ
  have h₁ (i) (hi : i ∈ U) : c.low ≤ i.low := by
    have ht := he i hi c (by simp)
    by_contra! hl
    have h' : ¬c.band.lo ≤ i.band.lo := not_le.mpr hl
    simp [BottomOrder.score,h'] at ht
  have h₂ (i) (hi : i ∈ V) : i.high < c.high := by
    have ht := (List.pairwise_cons.mp hv).1 i hi
    have hi' : c.band ≠ i.band := fun e ↦ hn (e.symm ▸ List.mem_map_of_mem hi)
    have hl : i.low < c.low := by
      by_contra! hl
      have h' : c.band.lo ≤ i.band.lo := hl
      simp [BottomOrder.score,h',hi'] at ht
    have h := hr hg' i (by simp [hi])
    apply lt_of_le_of_ne (no_through (c := i) h hh hl)
    intro e
    apply hs.2.2
    rw [e] at h
    change Reach _ (-c.high) (-c.low+1)
    have := c.le_high
    exact h.inverse.truncate (by omega) (by omega)
  exact ⟨U,c,V,rfl,hR,hg',⟨hg'.toSquare,h₁,fun _ hi ↦ (h₂ _ hi).le,
    hb hg' hh h₁ (fun _ hi ↦ (h₂ _ hi).le)⟩,h₂⟩
end

section
open Multiset

section
/-! ## Empty intervals and a separated first column -/

variable {x : Band}

/-- Consequences of one matching with the indicated pairs. -/
structure PrefixCounts : Prop where
  balanced : ∀ {D U V t}, Gives D (U ++ V) → Across D t (t-1) →
    (∀ i ∈ U, t ≤ i.low) → (∀ i ∈ V, i.high < t) → excess U = 0
  pure : ∀ {D U V t}, Gives D (U ++ V) → Below (2*t) D →
    (∀ i ∈ U, t ≤ i.low) → lower U = 0

theorem split_absent (hf : Fair I) (h : t ∉ entries I) :
    ∃ U V, I = U ++ V ∧ (∀ i ∈ U, t < i.low) ∧ (∀ i ∈ V, i.high < t) ∧
      entries U = (entries I).filter (t < ·) := by
  obtain ⟨U,V,he,hu,hv⟩ := split_at_gap hf h
  refine ⟨U,V,he,?_,?_,hu⟩
  · intro i hi
    have hh := subset_entries hi (Column.mem_entries.mpr ⟨le_rfl,i.le_high⟩)
    rw [hu] at hh
    exact (mem_filter.mp hh).2
  · intro i hi
    have hh := subset_entries hi (Column.mem_entries.mpr ⟨i.le_high,le_rfl⟩)
    rw [hv] at hh
    exact (mem_filter.mp hh).2

theorem gap_cut (h : PrefixCounts) (hg : Gives D I) (hf : Fair I) (hp : Gap D t) :
    ∃ U V, I = U ++ V ∧ (∀ i ∈ U, t ≤ i.low) ∧ (∀ i ∈ V, i.high < t) ∧ excess U = 0 := by
  obtain ⟨hc,ht⟩ := hp
  rw [← hg.labels] at ht
  obtain ⟨z,hz,hn⟩ : ∃ z, (z = t ∨ z = t-1) ∧ z ∉ entries I :=
    ht.elim (fun h ↦ ⟨_,.inl rfl,h⟩) (fun h ↦ ⟨_,.inr rfl,h⟩)
  obtain ⟨U,V,rfl,ha,hb,_⟩ := split_absent hf hn
  have ha' (i) (hi : i ∈ U) : t ≤ i.low := by have := ha i hi; omega
  have hb' (i) (hi : i ∈ V) : i.high < t := by have := hb i hi; omega
  exact ⟨_,_,rfl,ha',hb',h.balanced hg hc ha' hb'⟩

theorem Gives.merge (hg : Gives D (U ++ V)) (hf : Fair U)
    (hs : Signature U c.r c.s) (hp : c.s = 0) (hl : entries U = c.entries)
    (ha : Admissible (c :: V)) : Gives D (c :: V) := by
  have hh : Signature (c :: V) D.card D.card := by
    simpa [Signature,hs.1,hs.2] using hg.sig
  have he : entries (c :: V) = endpoints D := by
    rw [entries_cons,← hl,← entries_append,hg.labels]
  refine ⟨⟨hh,ha⟩,he,?_⟩
  intro p q w k hq hw H
  have hn : Encloses w (U ++ V) := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · have ht := hw.contains _ (List.mem_cons_self ..)
      have hh := subset_entries hi
      rw [hl] at hh
      exact ⟨ht.1.trans (Column.mem_entries.mp (hh (Column.mem_entries.mpr ⟨le_rfl,i.le_high⟩))).1,
        (Column.mem_entries.mp (hh (Column.mem_entries.mpr ⟨i.le_high,le_rfl⟩))).2.trans ht.2⟩
    exact hw.contains i (List.mem_cons_of_mem _ hi)
  have hw' : Cover p q (U ++ V) w k := ⟨hw.pure,hw.count,hw.low,hn⟩
  obtain ⟨X,hx,hD⟩ := hg.big hq hw' H
  refine ⟨X,?_,hD⟩
  have ht := (hw'.signature (hq ▸ hg.sig)).shift k
  have hs' := hs.shift k
  have hl' : entries (shift k U) = string (c.low+k) (c.r+c.s) := by
    rw [entries_shift,hl,Column.entries_eq]
    exact translate_string k c.low c.size
  have hm := merge_compact (H := H) (Y := X) [] (shift k (V ++ [w])) c.pos
    (.inr hp) hs' (hf.shift k) hl' (by simpa [shift,List.append_assoc] using ht)
  simpa [outside,Column.shift,shift] using hm.mp (by simpa [shift,List.append_assoc] using hx)
end

section
/-! ## Recombining a separated block of upper positions -/

variable {x : Band} {L : List Band}

def Band.upperColumn (x : Band) : Column := ⟨x.length,0,x.lo,by simpa using x.length_pos⟩

theorem Band.ext {x y : Band} (h : x.lo = y.lo) (he : x.hi = y.hi) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem Band.upper_band (x : Band) : x.upperColumn.band = x := by
  apply Band.ext
  · rfl
  · simp [upperColumn,Column.high,Column.size,Column.band]
    omega

theorem far_split (hf : Far D x) (hg : Gives D I) (hi : Fair I) :
    ∃ U V, I = U ++ V ∧ entries U = x.labels ∧ (∀ i ∈ U, x.lo ≤ i.low) ∧
      ∀ i ∈ V, i.high < x.lo := by
  obtain ⟨E,he,hE,_⟩ := hf
  have hn : x.lo-1 ∉ entries I := by
    rw [hg.labels,he,mem_add,Band.mem_labels]
    rintro (h|h)
    · omega
    · have := hE _ h
      omega
  obtain ⟨U,V,hI,hu,hv,h⟩ := split_absent hi hn
  rw [hg.labels,he,filter_add,filter_eq_self.mpr (fun z hz ↦ by
    have := Band.mem_labels.mp hz; omega),filter_eq_nil.mpr (fun z hz ↦ by
    have := hE _ hz; omega),add_zero] at h
  exact ⟨_,_,hI,h,fun i hi ↦ by have := hu i hi; omega,fun i hi ↦ by have := hv i hi; omega⟩

theorem Encoded.far (hp : PrefixCounts) (h : Encoded D L) (hf : Far D x)
    (hs : ∀ y ∈ L, y.hi < x.lo) : Encoded D (x :: L) := by
  obtain ⟨I,hg,hi,hL⟩ := h.sorted
  obtain ⟨U,V,rfl,he,hu,hv⟩ := far_split hf hg hi
  have h₀ := hp.pure hg hf.choose_spec.2.2 hu
  have h₁ : entries U = x.upperColumn.entries := by rw [he,← Column.band_entries,x.upper_band]
  have h₂ : Signature U x.upperColumn.r x.upperColumn.s := by
    have hc := congrArg card h₁
    rw [card_entries,Column.card_entries,rank_eq,Column.size] at hc
    change Signature U x.length 0
    change upper U + lower U = x.length+0 at hc
    exact ⟨by omega,h₀⟩
  have ha : Admissible (x.upperColumn :: V) := by
    apply admissible_cons.mpr
    refine ⟨?_,hi.append.2.admissible⟩
    intro i h'
    exact .inl (i.le_high.trans (hv _ h').le)
  refine ⟨_,hg.merge hi.append.1 h₂ rfl h₁ ha,?_⟩
  intro y hy
  rw [bands_cons,x.upper_band]
  rcases List.mem_cons.mp hy with rfl|hy
  · simp
  apply List.mem_cons_of_mem
  have hm := hL y hy
  rw [bands_append,List.mem_append] at hm
  refine hm.resolve_left ?_
  intro hn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  exact (hs i.band hy).not_ge ((hu _ hi).trans i.le_high)
end
end

end Upq.Aq

end
