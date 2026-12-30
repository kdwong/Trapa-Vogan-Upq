import Upq.Aq.ReturnColumn

/-! # Signature and range in the strict case of Theorem 29.3 -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}
variable {t : ℤ}
variable {U V : Columns}
variable {B : Columns} {w : Column}

/-- The first interval starts at zero in the common coordinates.
The second ends at q-p-1. -/
structure TwoCuts (p q : ℕ) (U : Columns) (c : Column) (B : Columns)
    (d : Column) (V : Columns) : Prop where
  first : Cut q U c (B ++ d :: V)
  second : Cut q (U ++ c :: B) d V
  low : c.low = 0
  high : d.high = (q:ℤ)-p-1
  lows : d.low < c.low
  highs : d.high < c.high

structure JoinedColumn (c d w : Column) : Prop where
  low : w.low = d.low
  high : w.high = c.high
  down : w.s = c.r

theorem join_exists (hl : d.low < c.low) : ∃ w, JoinedColumn c d w := by
  let n := c.s+(c.low-d.low).toNat
  refine ⟨⟨n,c.r,d.low,by unfold n; omega⟩,rfl,?_,rfl⟩
  simp only [Column.high,Column.size,n]
  omega

namespace TwoCuts

section
variable (h : TwoCuts p q U c B d V)
include h

theorem middle : excess B = (d.s:ℤ)-c.r := by
  have h₁ := h.first.balance
  have h₂ := h.second.balance
  rw [excess_append,excess_cons] at h₂
  omega

theorem bounds (e : Column) (he : e ∈ B) : d.low ≤ e.low ∧ e.high ≤ c.high :=
  ⟨h.second.above _ (by simp [he]),h.first.below _ (by simp [he])⟩

theorem sig (hw : JoinedColumn c d w) : Signature (turn U ++ [w] ++ turn B ++ V) p q := by
  have h₁ := h.first.counts
  have h₂ := h.first.balance
  have h₃ := h.middle
  have h₄ := h.low
  have h₅ := h.high
  obtain ⟨hl,ht,hs⟩ := hw
  simp only [Column.high,Column.size,Nat.cast_add] at h₅ ht
  simp only [Signature,upper_append,lower_append,excess,upper_cons,lower_cons,upper_nil,lower_nil,
    upper_turn,lower_turn] at h₁ h₂ h₃ ⊢
  omega

theorem adm (hw : JoinedColumn c d w) : Admissible (turn U ++ [w] ++ turn B ++ V) := by
  obtain ⟨hl,ht,hs⟩ := hw
  have h₀ := h.first.square.adm.remove
  rw [← List.append_assoc] at h₀
  have hi := h₀.remove
  obtain ⟨ha,hv,h₁⟩ := admissible_append.mp hi
  obtain ⟨hu,hb,h₂⟩ := admissible_append.mp ha
  have h₃ : ∀ i ∈ U, i.Before w := fun i h' ↦
    .inl (hl.trans_le (h.second.above _ (by simp [h'])))
  have h₄ : ∀ i ∈ B, w.Before i := fun i h' ↦ .inr ((h.bounds _ h').2.trans_eq ht.symm)
  have h₅ : ∀ i ∈ V, w.Before i := fun i h' ↦
    .inr ((h.second.below i h').trans (h.highs.le.trans_eq ht.symm))
  rw [List.append_assoc,List.append_assoc,admissible_turn_left,List.singleton_append,admissible_append]
  refine ⟨hu,admissible_cons.mpr ⟨?_,admissible_turn_left.mpr ?_⟩,?_⟩
  · simp only [List.forall_mem_append]
    exact ⟨by simpa [turn,Column.Before] using h₄,h₅⟩
  · exact admissible_append.mpr ⟨hb,hv,fun i h' ↦ h₁ i (by simp [h'])⟩
  intro i h'
  rw [List.forall_mem_cons,List.forall_mem_append]
  exact ⟨h₃ i h',by simpa [turn,Column.Before] using h₂ i h',h₁ i (by simp [h'])⟩
end

section
/-! ## The two consecutive fusions in the strict case -/

variable (h : TwoCuts p q U c B d V) (R : Wings p q 0 (U ++ c :: (B ++ d :: V)))
include h

theorem outer (w : Column) :
    ∃ e f, e.band = R.E.band ∧ f.band = R.L.band ∧ e.s = c.s ∧ f.s = d.r ∧
      Link (R.E :: (turn U ++ [w] ++ turn B ++ V) ++ [R.L])
        (U ++ e :: w :: (turn B ++ f :: turn V)) := by
  have h₁ : Encloses R.E U := by
    intro i hi
    exact ⟨h.low.ge.trans (h.first.above _ hi),by rw [R.E_high]; exact (R.high i (by simp [hi])).le⟩
  have h₂ : Encloses R.L V := by
    intro i hi
    exact ⟨(R.low i (by simp [hi])).le,by rw [R.L_high,zero_add,← h.high]; exact h.second.below _ hi⟩
  have := h.first.size
  have := h.second.size
  simp only [Column.size] at *
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    R.enter (w :: turn B) (by omega : c.s ≤ q) h.first.balance h₁
      (by omega : d.r ≤ q) h.second.last h₂

theorem inner (hw : JoinedColumn c d w)
    (he : e.band = R.E.band) (hf : f.band = R.L.band) (hs : e.s = c.s) (hv : f.s = d.r) :
    Link (e :: w :: (turn B ++ f :: turn V)) (c :: (B ++ d :: V) ++ [R.W]) := by
  have hc : c ∈ U ++ c :: (B ++ d :: V) := by simp
  have hd : d ∈ U ++ c :: (B ++ d :: V) := by simp
  obtain ⟨hel,heh,_⟩ := Column.band_eq he
  obtain ⟨g,hg⟩ := fuse_at (c := c) (e := e) (f := w)
    (by rw [heh,R.E_high]; exact R.high c hc)
    (by rw [hw.low]; exact h.lows) (hel.trans h.low.symm) hw.high hs hw.down
  have hg₁ := hg.left.trans hw.low
  have hg₂ := hg.ends.1.trans (heh.trans R.E_high)
  have hen : Encloses g (c :: B) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨hg₁.trans_le h.lows.le,hw.high.symm.trans_le (hg.top.le.trans_eq hg.ends.1.symm)⟩
    · exact ⟨hg₁.trans_le (h.bounds _ hi).1,
        (h.bounds _ hi).2.trans (hw.high.symm.trans_le (hg.top.le.trans_eq hg.ends.1.symm))⟩
  have hm : d.s ≤ g.size := by
    have hh := h.second.size
    have hk := R.large
    have := R.high d hd
    rw [Column.high] at hg₂
    unfold Column.size at hh
    have := h.lows
    have := h.low
    omega
  obtain ⟨g',hb,hl⟩ := g.lower_exists _ hm
  have ht : Travel g (turn (c :: B)) g' := by
    refine ⟨hb,?_⟩
    rw [excess_turn,excess_cons,h.middle,hl,hg.down,hs]
    omega
  have he' : Link (g :: c.turn :: turn B) ((c :: B) ++ [g']) := by simpa using ht.pass hen.turn
  obtain ⟨hg₃,hg₄,_⟩ := Column.band_eq hb
  have hh := R.fuse_exit hd (V := V) (by intro i hi; simp [hi]) (hg₄.trans hg₂)
    (hg₃.trans hg₁) hf (by rw [R.L_high,zero_add,h.high]) hl hv h.second.last
  have h₁ := hg.move.link.right (turn B ++ f :: turn V)
  have h₂ := he'.right (f :: turn V)
  have h₃ := hh.left (c :: B)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

end

end TwoCuts

/-! ## The intervals at the original rank -/

namespace TwoCuts
variable (h : TwoCuts p q U c B d V) (R : Wings p q 0 (U ++ c :: (B ++ d :: V)))
include h

theorem link (hw : JoinedColumn c d w) :
    Link (R.E :: (turn U ++ [w] ++ turn B ++ V) ++ [R.L])
      ((U ++ c :: (B ++ d :: V)) ++ [R.W]) := by
  obtain ⟨e,f,he,hf,hs,hv,hl⟩ := h.outer R w
  have hi := (h.inner R hw he hf hs hv).left U
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hi hl ⊢
  exact hl.trans hi

theorem realize (G : UnitaryPair p q) (hp : 0 < p)
    (hg : Gives D (U ++ c :: (B ++ d :: V))) (hq : D.card = q) :
    ∃ Y : Representations.{0} G.pair, Y.IsHarishChandra ∧ Y.IsIrreducible ∧
      Presentation G Y ∧ Represents G Y D (origin p q) := by
  obtain ⟨w,hw⟩ := join_exists h.lows
  obtain ⟨R⟩ := Wings.exists_for p q 0 (U ++ c :: (B ++ d :: V))
  have he := R.produce G hg hq (h.sig hw) (h.adm hw) (by omega) (h.link R hw)
  rw [sub_zero] at he
  exact he.presentation (h.sig hw) (h.adm hw)

end TwoCuts

def Encoded (D : Rows) (L : List Band) :=
  ∃ I, Gives D I ∧ ∀ x ∈ L, x ∈ bands I

def Separates : Prop :=
  ∀ {D : Rows} {U V : Columns} {c : Column}, Gives D (U ++ c :: V) →
    Fair (U ++ c :: V) → Across D c.low c.high → Cut D.card U c V

theorem Encoded.sorted {L : List Band} (h : Encoded D L) :
    ∃ I, Gives D I ∧ Fair I ∧ ∀ x ∈ L, x ∈ bands I := by
  obtain ⟨I,hg,hi⟩ := h
  obtain ⟨J,hJ,hR,hg'⟩ := hg.sort
  exact ⟨J,hg',hJ,fun x hx ↦ hR.perm.mem_iff.mp (hi x hx)⟩

theorem split_band {x : Band} (h : x ∈ bands I) :
    ∃ U c V, c.band = x ∧ I = U ++ c :: V := by
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hc
  exact ⟨U,c,V,e,rfl⟩

theorem split_bands {x y : Band} (h : Fair I) (hx : x ∈ bands I) (hy : y ∈ bands I)
    (ha : Above x y) :
    ∃ U c B d V, c.band = x ∧ d.band = y ∧ I = U ++ c :: (B ++ d :: V) := by
  obtain ⟨U,c,I,rfl,rfl⟩ := split_band hx
  have hh : y ∈ bands I := by
    by_contra hn
    rw [bands_append,bands_cons,List.mem_append,List.mem_cons] at hy
    obtain ⟨ha,hb⟩ := ha
    simp only [Column.band] at ha hb
    rcases hy with hy|e|he
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
      have he := (List.pairwise_append.mp h).2.2 d hd c (by simp)
      simp only [Column.center,Column.band] at ha hb he
      omega
    · subst y
      simp [Column.band] at ha
    · exact hn he
  obtain ⟨B,d,V,rfl,rfl⟩ := split_band hh
  exact ⟨U,c,B,d,V,rfl,rfl,rfl⟩

theorem at_rank (hs : Separates) (hd : ∀ {D L}, Design D L → Encoded D L) :
    ReturnToRank := by
  intro p q D G hp _ hq _ h
  rcases h with ⟨x,hl,ht,hc,hx⟩|⟨x,y,hl,ht,ha,hc,he,hx⟩
  · obtain ⟨I,hg,hf,hi⟩ := (hd hx).sorted
    obtain ⟨U,c,V,rfl,rfl⟩ := split_band (hi x (by simp))
    have hm : Cut q U c V := hq ▸ hs hg hf hc
    change c.low = 0 at hl
    change c.high = _ at ht
    rw [Column.high] at ht
    have hr : p + c.size = q := by omega
    have hy := hm.lift hr G hg hq
    rw [hl,sub_zero] at hy
    exact hy.presentation (hm.interior hr) hm.interior_range
  obtain ⟨I,hg,hf,hi⟩ := (hd hx).sorted
  obtain ⟨U,c,B,d,V,rfl,rfl,rfl⟩ := split_bands hf (hi x (by simp)) (hi y (by simp)) ha
  have h₁ : Cut q U c (B ++ d :: V) := hq ▸ hs hg hf hc
  have h₂ : Cut q (U ++ c :: B) d V := by
    rw [← hq]
    apply hs _ _ he
    · simpa [List.append_assoc] using hg
    · simpa [List.append_assoc] using hf
  exact TwoCuts.realize ⟨h₁,h₂,hl,ht,ha.1,ha.2⟩ G hp hg hq

end Upq.Aq

end
