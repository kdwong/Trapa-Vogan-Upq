import Upq.Aq.Adjoin
import Upq.Aq.Far

/-! # Operations on prescribed strings in Section 28

The inductive predicate records how the strings are obtained.
Its interpretation by character inductions is proved separately.
The signatures of strings that are retained may change. -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}


/-- The two possible empty chains have different missing labels.
Either missing label prevents a column from meeting both sides. -/
def Gap (D : Rows) (t : ℤ) :=
  Across D t (t-1) ∧ (t ∉ endpoints D ∨ t-1 ∉ endpoints D)

inductive Design : Rows → List Band → Prop
  | empty : Design 0 []
  | forget {D : Rows} {I J : List Band} (h : Design D I) (sub : ∀ c ∈ J, c ∈ I) : Design D J
  | reflect {D : Rows} {c : Band} (h : Design (dual D) [c.flip]) : Design D [c]
  | loop {D : Rows} {I : List Band} {u : Angular.Row} (he : Extreme u D) (hu : u.v = u.u)
      (h : Design D I) : Design (u ::ₘ D) I
  | point {D : Rows} {I : List Band} {u : Angular.Row} (he : Extreme u D) (hu : u.v < u.u)
      (hg : Gap D (u.v+1)) (h : Design D I) :
      Design (u ::ₘ D) (Band.point u.v :: I)
  | extend {D : Rows} {I : List Band} {c : Band} {u : Angular.Row} (he : Extreme u D) (hu : u.v < u.u) (hc : c.lo = u.v+1)
      (ha : Across D c.lo c.hi) (hne : ∀ d ∈ I, d ≠ c)
      (h : Design D (c :: I)) : Design (u ::ₘ D) (c.grow :: I)
  | back {D S : Rows} {c : Band} {I : List Band} (hp : positive D) (hf : Forward D c) (hm : Step D c.lo c.hi S)
      (hq : positive S) (hr : Reverse S c.up) (hne : ∀ d ∈ I, d ≠ c.up)
      (h : Design S (c.up :: I)) : Design D (c :: I)
  | top {D : Rows} {c : Band} {I : List Band} (hf : Far D c) (hi : ∀ d ∈ I, d.hi < c.lo)
      (h : Design D I) : Design D (c :: I)

theorem Design.omit (h : Design D (c :: I)) : Design D I :=
  h.forget fun _ hd ↦ List.mem_cons_of_mem _ hd

theorem absent_lo (h : Extent D t (t-1)) : t ∉ endpoints D := by
  intro ht
  rcases mem_add.mp ht with he|he
  · obtain ⟨u,hu,he⟩ := mem_map.mp he
    exact (absent h hu).1 he
  · obtain ⟨u,hu,he⟩ := mem_map.mp he
    exact (absent h hu).2 he

theorem gap_forward (hp : positive D) (ht : polynomial D t) (he : Extent D t (t-1)) :
    Gap D t := ⟨across hp ht he,.inl (absent_lo he)⟩

theorem gap_reverse (hp : positive D) (ht : polynomial (dual D) (-x))
    (he : ReverseExtent D (x+1) x) : Gap D (x+1) := by
  rw [Gap,add_sub_cancel_right]
  refine ⟨reverse_across hp ht he,.inr ?_⟩
  rw [ReverseExtent,show -(x+1) = -x-1 by omega] at he
  intro hx
  rcases mem_add.mp hx with h|h
  · obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    exact (absent he (dual_mem.mpr hu)).2 rfl
  · obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    exact (absent he (dual_mem.mpr hu)).1 rfl

end Upq.Aq

/-! # Inserting one forward interval at smaller cardinality -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}

variable {n : ℕ}

def Before (n : ℕ) := ∀ {D : Rows} {I : List Band}, D.card < n → positive D →
  Separated I → Prescribed D I → Design D I

structure Earlier (D : Rows) (c : Band) (I : List Band) : Prop where
  sep : Separated I
  rev : Prescribed D I
  above : ∀ d ∈ I, Above c d
  join : ∀ d ∈ I, Joined D c.lo d

theorem Earlier.up_sep (h : Earlier D c I) : Separated (c.up :: I) := by
  refine separated_cons.mpr ⟨fun d hd ↦ ?_,h.sep⟩
  obtain ⟨h₁,h₂⟩ := h.above d hd
  simp only [Higher,Band.up]
  omega

theorem Earlier.after (h : Earlier D c I) (hs : ExteriorSigns) (hp : positive D)
    (hf : Forward D c) (hm : Step D c.lo c.hi S) : Earlier S c.up I := by
  have hh (d) (hd : d ∈ I) := (h.join d hd).persist hs hp hf (h.rev d hd) (h.above d hd) hm
  refine ⟨h.sep,fun d hd ↦ (hh d hd).2,fun d hd ↦ ?_,fun d hd ↦ (hh d hd).1⟩
  obtain ⟨h₁,h₂⟩ := h.above d hd
  simp only [Above,Band.up]
  omega

theorem Earlier.distinct (h : Earlier D c I) : ∀ d ∈ I, d ≠ c := by
  rintro d hd rfl
  exact lt_irrefl _ (h.above d hd).1

theorem move_card (hm : Step D t x S) : S.card = D.card := by
  obtain ⟨_,hr,_⟩ := hm
  exact hr.bounds.2

theorem Before.forward (ih : Before n) (hs : ExteriorSigns) (hn : D.card < n)
    (hp : positive D) (hf : Forward D c) (h : Earlier D c I) : Design D (c :: I) := by
  obtain ⟨S,hm⟩ := hf.2.move
  obtain ⟨hq,_,hr⟩ := hf.after hs hp hm
  have ha := h.after hs hp hf hm
  apply Design.back hp hf hm hq hr ha.distinct
  exact ih ((move_card hm).trans_lt hn) hq h.up_sep (prescribed_cons.mpr ⟨hr,ha.rev⟩)

theorem restore_point (he : Extreme u D) (hu : u.v < u.u)
    (hp : positive D) (ht : polynomial D (u.v+1))
    (hg : Extent D (u.v+1) u.v) (h : Design D I) : Design (u ::ₘ D) I :=
  (Design.point he hu (gap_forward hp ht (by rwa [add_sub_cancel_right])) h).omit

theorem Before.restore (ih : Before n) (hs : ExteriorSigns) (hn : D.card < n)
    (hp : positive (u ::ₘ D)) (he : Extreme u D)
    (hi : Separated I) (hr : Prescribed D I)
    (hmore : ∀ d ∈ I, d.lo ≤ u.v ∧ d.hi < u.u ∧ Reverse (u ::ₘ D) d ∧
      (u.v < d.hi → Reach D (u.v+1) (d.hi+1))) : Design (u ::ₘ D) I := by
  obtain ⟨hd,ht⟩ := (greatest_pair he).mp hp
  rcases u.valid.eq_or_lt with h|h
  · exact Design.loop he h (ih hn hd hi hr)
  obtain ⟨S,r,hm⟩ := chain_exists D (u.v+1)
  let a := stopLabel D (u.v+1) r - 1
  have ha : Extent D (u.v+1) a := Step.exact (S := S) ⟨r,hm,by unfold a; omega⟩
  have hb := ha.1.bound
  by_cases h₀ : a = u.v
  · rw [h₀] at ha
    exact restore_point he h hd ht ha (ih hn hd hi hr)
  let e : Band := ⟨u.v+1,a,by omega⟩
  have hf : Forward D e := ⟨ht,ha⟩
  have hl : Earlier D e I := by
    refine ⟨hi,hr,fun d h' ↦ ?_,fun d h' ↦ ?_⟩
    · obtain ⟨h₁,h₂,_,h₃⟩ := hmore d h'
      refine ⟨by change _ < u.v+1; omega,?_⟩
      change d.hi < a
      by_cases h₄ : u.v < d.hi
      · have := ha.maximal (h₃ h₄)
        omega
      omega
    · obtain ⟨_,h₂,h₃,_⟩ := hmore d h'
      exact (Extreme.adjoin he hp h₃ h₂).1
  exact (Design.extend he h rfl (hf.across hd) hl.distinct
    (ih.forward hs hn hd hf hl)).omit

end Upq.Aq

/-! # The case of extension at the highest interval in Theorem 28.7 -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}

variable {n : ℕ}

theorem earlier_delete (he : Extreme u D) (hp : positive (u ::ₘ D))
    (hd : Reverse (u ::ₘ D) d) (hl : d.lo < u.v) (hu : d.hi < u.u) : Reverse D d := by
  refine ⟨(Extreme.adjoin he hp hd hu).2,?_⟩
  rcases hd.2.delete he hl.le d.ok with h|h
  · exact h
  · exact (hl.ne h.1.symm).elim

theorem Before.shortened (ih : Before n) (hn : D.card < n)
    (he : Extreme u D) (hp : positive D) (hl : u.v = c.lo) (hu : c.hi < u.u)
    (hg : polynomial (dual D) (-c.hi)) (hs : Separated (c :: I)) (hr : Prescribed D I)
    (hd : ReverseExtent D (c.lo+1) c.hi) : Design (u ::ₘ D) (c :: I) := by
  obtain ⟨hc,hi⟩ := separated_cons.mp hs
  have ho := c.ok
  have h : u.v < u.u := by omega
  rcases ho.eq_or_lt with eq|e
  · have hh := hd
    rw [eq] at hh
    have hh' := gap_reverse hp hg hh
    rw [← eq,← hl] at hh'
    have h' : Band.point u.v = c := by cases c; simp_all [Band.point]
    rw [← h']
    exact Design.point he h hh' (ih hn hp hi hr)
  · let d : Band := ⟨c.lo+1,c.hi,by omega⟩
    have h₁ : ∀ a ∈ I, Higher d a := by
      intro a ha
      obtain ⟨h₁,h₂⟩ := hc _ ha
      exact ⟨by change a.lo < c.lo+1; omega,h₂⟩
    have h₂ : ∀ a ∈ I, a ≠ d := by
      rintro a ha rfl
      exact lt_irrefl _ (h₁ _ ha).1
    have hd' : Reverse D d := ⟨hg,hd⟩
    have ht := ih hn hp (separated_cons.mpr ⟨h₁,hi⟩) (prescribed_cons.mpr ⟨hd',hr⟩)
    have he' : d.grow = c := by simp [d,Band.grow]
    rw [← he']
    exact Design.extend he h (by show c.lo+1 = u.v+1; rw [hl]) (hd'.across hp) h₂ ht

theorem Before.extension (ih : Before n) (hs : ExteriorSigns) (hn : D.card = n)
    (hp : positive D) (hi : Separated (c :: I)) (hr : Prescribed D (c :: I))
    (hx : Reach D c.lo (c.hi+1)) : Design D (c :: I) := by
  have hh := hx.bound
  have ho := c.ok
  obtain ⟨u,R,rfl,he⟩ := extreme_row (card_pos.mp (by omega : 0 < D.card))
  have hn' : R.card < n := by rw [card_cons] at hn; omega
  have hc := hr c (by simp)
  obtain ⟨hu,hl⟩ := he.covers hx (hc.across hp) ho
  obtain ⟨hd,_⟩ := (greatest_pair he).mp hp
  have hh : Prescribed R I := by
    intro d hm
    obtain ⟨h₁,h₂⟩ := (separated_cons.mp hi).1 d hm
    exact earlier_delete he hp (hr d (by simp [hm])) (by omega) (by omega)
  obtain ⟨_,hg⟩ := Extreme.adjoin he hp hc hu
  rcases hc.2.delete he hl ho with h|⟨h₁,h₂⟩
  · apply ih.restore hs hn' hp he hi (prescribed_cons.mpr ⟨⟨hg,h⟩,hh⟩)
    intro d hm
    have he' : d.lo ≤ c.lo ∧ d.hi ≤ c.hi := by
      rcases List.mem_cons.mp hm with rfl|hm
      · exact ⟨le_rfl,le_rfl⟩
      · obtain ⟨h₃,h₄⟩ := (separated_cons.mp hi).1 d hm
        omega
    refine ⟨by omega,by omega,hr d hm,fun hlt ↦ ?_⟩
    exact ((hx.tail_after_delete he hl (by omega)).shorten (a := u.v+1)
      (by omega) (by omega)).truncate (by omega) (by omega)
  · exact ih.shortened hn' he hd h₁ hu hg hi hh h₂

end Upq.Aq

/-! # Simultaneous prescription, Theorem 28.7 -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset
variable {D S R : Rows} {c d e : Band} {I : List Band}
  {t x z : ℤ} {u v : Angular.Row}

variable {n k m : ℕ}

def AtSize (n k : ℕ) := ∀ {D : Rows} {I : List Band}, D.card = n → I.length = k →
  positive D → Separated I → Prescribed D I → Design D I

/-- One less prescribed column suffices after sufficiently many
translations. If the length increases earlier, use the extension case
at that same cardinality and number of prescribed columns. -/
theorem Before.translate (ih : Before n) (hs : ExteriorSigns) (small : AtSize n I.length)
    (hn : D.card = n) (hp : positive D) (hc : Reverse D c)
    (hi : Separated (c :: I)) (ha : Earlier D c I) (hb : Margin D c m) :
    Design D (c :: I) := by
  induction m generalizing D c with
  | zero =>
    apply Design.top hb.zero _ (small hn rfl hp ha.sep ha.rev)
    intro d hd
    obtain ⟨E,he,hu,_⟩ := hb.zero
    by_contra! e
    have hh := (ha.above _ hd).1
    obtain ⟨U,hU,hR⟩ := (ha.rev _ hd).2.reach
    obtain ⟨R,hR'⟩ := Multiset.le_iff_exists_add.mp hU
    have hm := hR.end_mem (z := c.lo-1) (by omega) (by omega)
    have hm' : c.lo-1 ∈ endpoints D := by
      rw [hR',ends_add]; exact mem_add.mpr (.inl hm)
    rw [he,mem_add] at hm'
    have hl' := hu _ (hm'.resolve_left (fun h ↦ by have := Band.mem_labels.mp h; omega))
    omega
  | succ m recM =>
    by_cases h : Reach D c.lo (c.hi+1)
    · exact ih.extension hs hn hp hi (prescribed_cons.mpr ⟨hc,ha.rev⟩) h
    have hf : Forward D c := ⟨hc.start hs hp,hc.2.reach,h⟩
    obtain ⟨S,hm⟩ := hf.2.move
    obtain ⟨hq,_,hr⟩ := hf.after hs hp hm
    have ha' := ha.after hs hp hf hm
    exact Design.back hp hf hm hq hr ha'.distinct
      (recM ((move_card hm).trans hn) hq hr ha.up_sep ha' (hb.next hm))

theorem Before.all (ih : Before n) (hs : ExteriorSigns) (k : ℕ) : AtSize n k := by
  induction k with
  | zero =>
    intro D I hn hi hp _ _
    obtain rfl : I = [] := List.length_eq_zero_iff.mp hi
    by_cases h : D = 0
    · subst D
      exact Design.empty
    obtain ⟨u,R,rfl,he⟩ := extreme_row h
    rw [card_cons] at hn
    exact ih.restore hs (by omega) hp he (by simp [Separated]) (by simp [Prescribed]) (by simp)
  | succ k small =>
    intro D I hn hi hp hsep hrev
    cases I with
    | nil => simp at hi
    | cons c I =>
      simp only [List.length_cons,Nat.succ.injEq] at hi
      subst k
      obtain ⟨hc,hr⟩ := prescribed_cons.mp hrev
      obtain ⟨h₁,h₂⟩ := separated_cons.mp hsep
      obtain ⟨m,hm⟩ := margin_exists hc.2.reach
      have ha : Earlier D c I :=
        ⟨h₂,hr,fun d hd ↦ (h₁ _ hd).above,fun d hd ↦ hc.join (hr d hd) (h₁ d hd) hs hp⟩
      exact ih.translate hs small hn hp hc hsep ha hm

theorem simultaneous (hs : ExteriorSigns) (hp : positive D)
    (hi : Separated I) (hr : Prescribed D I) : Design D I := by
  suffices ∀ n, Before n from this (D.card+1) (by omega) hp hi hr
  intro n
  induction n with
  | zero => intro T J ht; omega
  | succ n ih =>
    intro T J ht hp' hi' hr'
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with he|he
    · exact ih he hp' hi' hr'
    exact ih.all hs _ he rfl hp' hi' hr'

end Upq.Aq
