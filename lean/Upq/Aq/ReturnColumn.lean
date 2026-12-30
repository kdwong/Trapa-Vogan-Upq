import Upq.Aq.Interior

/-! # A balanced cut at a specified string -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}
variable {t : ℤ}
variable {U V : Columns}

structure Cut (q : ℕ) (U : Columns) (c : Column) (V : Columns) : Prop where
  square : Square q (U ++ c :: V)
  above : ∀ d ∈ U, c.low ≤ d.low
  below : ∀ d ∈ V, d.high ≤ c.high
  balance : excess U = c.s

theorem admissible_turn : Admissible (turn I) ↔ Admissible I := by
  rw [admissible_iff,turn,List.pairwise_map,admissible_iff]
  unfold Column.Before
  simp

theorem Admissible.remove (h : Admissible (U ++ c :: V)) : Admissible (U ++ V) := by
  obtain ⟨hu,hv,he⟩ := admissible_append.mp h
  exact admissible_append.mpr ⟨hu,(admissible_cons.mp hv).2,fun x hx y hy ↦
    he x hx y (List.mem_cons_of_mem _ hy)⟩

theorem admissible_turn_left : Admissible (turn I ++ J) ↔ Admissible (I ++ J) := by
  rw [admissible_append,admissible_append,admissible_turn]
  simp [turn,Column.Before]

theorem admissible_turn_right : Admissible (I ++ turn J) ↔ Admissible (I ++ J) := by
  rw [admissible_append,admissible_append,admissible_turn]
  simp [turn,Column.Before]

theorem Column.lower_exists (c : Column) (s : ℕ) (h : s ≤ c.size) :
    ∃ d : Column, d.band = c.band ∧ d.s = s := by
  have hh : 0 < c.size := c.pos
  let d : Column := ⟨c.size-s,s,c.low,by omega⟩
  have hs : d.size = c.size := Nat.sub_add_cancel h
  exact ⟨d,by simp only [Column.band,Column.high,hs]; rfl,rfl⟩

theorem Column.size_eq (h : c.band = d.band) : c.size = d.size := by
  obtain ⟨h₁,h₂,_⟩ := Column.band_eq h
  simp only [Column.high] at h₂
  omega

namespace Cut
variable (h : Cut q U c V)
include h

theorem counts : upper U + c.r + upper V = q ∧ lower U + c.s + lower V = q := by
  simpa [Signature,add_assoc] using h.square.sig

theorem last : excess V = -(c.r:ℤ) := by
  have := h.balance
  have := h.counts
  unfold excess at *
  omega

theorem size : c.size ≤ q := by
  have := h.balance
  have := h.counts
  unfold excess at *
  unfold Column.size
  omega

theorem interior (hp : p + c.size = q) : Signature (turn U ++ V) p q := by
  have := h.balance
  have := h.counts
  unfold excess at *
  unfold Column.size at hp
  simp only [Signature,upper_append,lower_append,upper_turn,lower_turn]
  omega

theorem interior_range : Admissible (turn U ++ V) :=
  admissible_turn_left.mpr h.square.adm.remove

theorem shifted (a : ℤ) (hl : ∀ d ∈ U, (c.shift a).low ≤ d.low)
    (hr : ∀ d ∈ V, d.high ≤ (c.shift a).high) : Cut q U (c.shift a) V := by
  refine ⟨⟨?_,?_⟩,hl,hr,h.balance⟩
  · simpa [Signature] using h.square.sig
  obtain ⟨hu,hv,he⟩ := admissible_append.mp h.square.adm
  refine admissible_append.mpr ⟨hu,admissible_cons.mpr
    ⟨fun i hi ↦ .inr (hr i hi),(admissible_cons.mp hv).2⟩,?_⟩
  intro i hi j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact .inl (hl _ hi)
  · exact he _ hi _ (List.mem_cons_of_mem _ hj)

end Cut

/-! ## Bringing the two exterior columns to the middle -/

namespace Wings
variable (R : Wings p q t J)

theorem left_end {s : ℕ} (hs : s ≤ q) (hu : excess U = s) (he : Encloses R.E U) :
    ∃ e, e.band = R.E.band ∧ e.s = s ∧ Link (R.E :: turn U) (U ++ [e]) := by
  have := R.large
  obtain ⟨e,hb,hf⟩ := R.E.lower_exists s (by simp [E,outside,Column.size]; omega)
  have ht : Travel R.E (turn U) e := ⟨hb,by simp [hf,hu,E,outside]⟩
  exact ⟨e,hb,hf,by simpa using ht.pass he.turn⟩

theorem right_end {s : ℕ} (hs : s ≤ q) (hv : excess V = -(s:ℤ)) (he : Encloses R.L V) :
    ∃ f, f.band = R.L.band ∧ f.s = s ∧ Link (V ++ [R.L]) (f :: turn V) := by
  have := R.large
  obtain ⟨f,hb,hf⟩ := R.L.lower_exists s (by simp [L,outside,Column.size]; omega)
  have ht : Travel R.L V f := ⟨hb,by simp [hf,hv,L,outside]⟩
  exact ⟨f,hb,hf,ht.cross he⟩

theorem enter {s v : ℕ} (K : Columns)
    (hs : s ≤ q) (hu : excess U = s) (he : Encloses R.E U)
    (hv : v ≤ q) (hb : excess V = -(v:ℤ)) (hf : Encloses R.L V) :
    ∃ e f, e.band = R.E.band ∧ f.band = R.L.band ∧ e.s = s ∧ f.s = v ∧
      Link (R.E :: (turn U ++ K ++ V) ++ [R.L]) (U ++ e :: (K ++ f :: turn V)) := by
  obtain ⟨e,h₁,h₂,he'⟩ := R.left_end hs hu he
  obtain ⟨f,h₃,h₄,hf'⟩ := R.right_end hv hb hf
  refine ⟨e,f,h₁,h₃,h₂,h₄,?_⟩
  have h₅ := he'.right (K ++ V ++ [R.L])
  have h₆ := hf'.left (U ++ e :: K)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h₅ h₆ ⊢
  exact h₅.trans h₆

theorem exit {e g : Column} (hw : e.band = R.W.band) (hg : g ∈ J) (hv : V ⊆ J)
    (hs : (e.s:ℤ) = g.s-g.r-excess V) :
    Link (e :: g.turn :: turn V) (g :: V ++ [R.W]) := by
  have hn := R.cover.contains
  have h : Encloses R.W (g :: V) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hn _ hg
    · exact hn _ (hv hi)
  have ht : Travel e (turn (g :: V)) R.W :=
    ⟨hw.symm,by simp only [W,outside,excess_turn,excess_cons]; omega⟩
  simpa using ht.pass (h.turn.same hw)

end Wings

/-! ## Removing a prescribed column at exact balance -/

theorem fuse_at (he : c.high < e.high) (hf : f.low < c.low)
    (ht : e.low = c.low) (hb : f.high = c.high)
    (hs : e.s = c.s) (hu : f.s = c.r) :
    ∃ g, Fusion e f g c.turn := by
  have hh : c.s < f.r := by
    simp only [Column.high,Column.size,Nat.cast_add] at hb
    omega
  have hk : 0 < e.r+f.r-c.s+c.s := by omega
  refine ⟨⟨e.r+f.r-c.s,c.s,f.low,hk⟩,hb.trans_lt he,by omega,?_,rfl,ht.symm,?_,hs.symm,
    hs.symm,hu.symm⟩
  · rw [hb,ht,hs,hu]
    simp only [Column.high,Column.size,Nat.cast_add]
    omega
  · dsimp
    omega

theorem Column.same_band (hl : c.low = d.low) (hh : c.high = d.high) : c.band = d.band := by
  simp [Column.band,hl,hh]

theorem Wings.fuse_exit (R : Wings p q t J) (hc : c ∈ J) (hV : V ⊆ J)
    (he : e.high = t+R.m-1) (hl : e.low = c.low) (hf : f.band = R.L.band)
    (hh : R.L.high = c.high) (hs : e.s = c.s) (hu : f.s = c.r)
    (hv : excess V = -(c.r:ℤ)) : Link (e :: f :: turn V) (c :: V ++ [R.W]) := by
  obtain ⟨hfl,hfh,_⟩ := Column.band_eq hf
  obtain ⟨g,hg⟩ := fuse_at (e := e) (f := f) ((R.high c hc).trans_eq he.symm)
    (hfl.trans_lt (R.low c hc)) hl (hfh.trans hh) hs hu
  have hw : g.band = R.W.band :=
    Column.same_band (hg.left.trans hfl) (hg.ends.1.trans (he.trans R.W_high.symm))
  exact (hg.move.link.right (turn V)).trans (R.exit hw hc hV (by rw [hg.down,hs,hv]; omega))

namespace Cut
variable (h : Cut q U c V) (hp : p + c.size = q)
include h hp

theorem link (R : Wings p q c.low (U ++ c :: V)) :
    Link (R.E :: (turn U ++ V) ++ [R.L]) ((U ++ c :: V) ++ [R.W]) := by
  have hc : c ∈ U ++ c :: V := by simp
  have hz : R.L.high = c.high := by rw [R.L_high,Column.high]; omega
  have h₁ : Encloses R.E U := by
    intro d hd
    exact ⟨h.above _ hd,by rw [R.E_high]; exact (R.high _ (by simp [hd])).le⟩
  have h₂ : Encloses R.L V := by
    intro d hd
    exact ⟨(R.low _ (by simp [hd])).le,by rw [hz]; exact h.below _ hd⟩
  have hc' := h.size
  unfold Column.size at hc'
  obtain ⟨e,f,he,hf,hs,hu,he'⟩ :=
    R.enter [] (by omega : c.s ≤ q) h.balance h₁ (by omega : c.r ≤ q) h.last h₂
  obtain ⟨hel,heh,_⟩ := Column.band_eq he
  have h' := R.fuse_exit hc (V := V) (fun i hi ↦ by simp [hi]) (heh.trans R.E_high)
    hel hf hz hs hu h.last
  simp only [List.append_nil,List.nil_append,List.append_assoc] at he' ⊢
  exact he'.trans (h'.left U)

theorem lift (G : UnitaryPair p q) (hg : Gives D (U ++ c :: V)) (hq : D.card = q) :
    Produces G (turn U ++ V) D (p-c.low) := by
  obtain ⟨R⟩ := Wings.exists_for p q c.low (U ++ c :: V)
  have := c.pos
  unfold Column.size at hp
  exact R.produce G hg hq (h.interior hp) h.interior_range (by omega) (h.link hp R)

theorem restore (G : UnitaryPair p q) (hu : Uniform) (hq : D.card = q)
    (hl : entries (U ++ c :: V) = endpoints D) (hz : Produces G (turn U ++ V) D (p-c.low)) :
    Gives D (U ++ c :: V) := by
  obtain ⟨R⟩ := Wings.exists_for p q c.low (U ++ c :: V)
  have := c.pos
  unfold Column.size at hp
  exact R.restore G hu hq (h.interior hp) h.interior_range (by omega) h.square hl (h.link hp R) hz

end Cut

/-! ## The exact return of Section 27 -/

theorem Produces.presentation (h : Produces G I D p) (hs : Signature I p q) (ha : Admissible I) :
    ∃ Y : Representations.{0} G.pair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      Presentation G Y ∧ Represents G Y D (origin p q) := by
  obtain ⟨Y,hy,hD⟩ := h
  have hn := HC_nonzero hD.nontrivial
  obtain ⟨hc,hi⟩ := External.mediocre (hs.shift _) (ha.shift _) hy hn
  rw [show originAt p q p = origin p q by unfold originAt origin; omega] at hD
  exact ⟨Y,hc,hi,Aq.presentation (hs.shift _) (ha.shift _) hy hn,hD⟩

theorem Produces.back (h : Produces G I S (p-(t+1))) (hs : Signature I p q)
    (ha : Admissible I) {z : ℤ} (hr : origin p q = t-z) (hm : Step D t z S)
    (hp : Opposition.positive S) (ht : Opposition.polynomial (dual S) (-(z+1))) :
    Produces G I D (p-t) := by
  obtain ⟨X,hx,hD⟩ := h
  rw [originAt_start] at hD
  have hn := HC_nonzero hD.nontrivial
  obtain ⟨_,_,hu⟩ := unitary_induction (hs.shift _) (ha.shift _) hx hn
  obtain ⟨Y,⟨T⟩,hy⟩ := det_twist G X 1
  have he := (hy (hs.shift _)).mp hx
  rw [shift_twice,show 1 + ((p:ℤ)-(t+1)) = p-t by omega] at he
  have hn' := T.e.symm.injective.nontrivial
  obtain ⟨hc,hi⟩ := External.mediocre (hs.shift _) (ha.shift _) he hn'
  refine ⟨Y,he,?_⟩
  rw [originAt_start]
  exact hD.backward hu hc hi T hr hm hp ht

theorem Column.up (c : Column) : (c.shift 1).band = c.band.up := by
  simp [Column.band,Band.up]

theorem Cut.back (hu : Uniform) (h : Cut S.card U (c.shift 1) V)
    (hg : Gives S (U ++ (c.shift 1) :: V)) (hb : ∀ d ∈ V, d.high ≤ c.high)
    (hm : Step D c.low c.high S) (hp : Opposition.positive S)
    (ht : Opposition.polynomial (dual S) (-(c.high+1))) : Gives D (U ++ c :: V) := by
  have hk : Cut S.card U c V := by
    have hl (d) (hd : d ∈ U) : ((c.shift 1).shift (-1)).low ≤ d.low := by
      have hh := h.above _ hd
      rw [Column.shift_low]
      omega
    simpa only [Column.shift_shift,add_neg_cancel,Column.shift_zero] using
      h.shifted (-1) hl (by simpa only [Column.shift_shift,add_neg_cancel,Column.shift_zero] using hb)
  let p := S.card-c.size
  have hq : p+c.size = S.card := Nat.sub_add_cancel hk.size
  obtain ⟨G⟩ := Upq.External.standardPair p S.card
  apply hk.restore hq G hu (step_count hm)
  · have he := moved_labels (c := c.band) hm
    rw [← hg.labels,← Column.up,Column.band_entries,Column.band_entries,entries_append,entries_cons] at he
    rw [entries_append,entries_cons]
    apply add_left_cancel (a := (c.shift 1).entries)
    rw [← he]
    ac_rfl
  have hr : origin p S.card = c.low-c.high := by unfold origin Column.high; omega
  exact (h.lift hq G hg rfl).back (hk.interior hq) hk.interior_range hr hm hp ht

end Upq.Aq

end
