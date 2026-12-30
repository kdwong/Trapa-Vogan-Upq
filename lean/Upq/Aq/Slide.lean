import Upq.Aq.LocalMoves

/-! # Sorting by the restored centers -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}

def Column.Before (c d : Column) : Prop := d.low ≤ c.low ∨ d.high ≤ c.high
def bands (I : Columns) := I.map Column.band
@[simp] theorem bands_nil : bands [] = [] := rfl
@[simp] theorem bands_cons (c : Column) (I : Columns) : bands (c :: I) = c.band :: bands I := rfl
@[simp] theorem bands_append (I J : Columns) : bands (I ++ J) = bands I ++ bands J := List.map_append
@[simp] theorem bands_turn (I : Columns) : bands (turn I) = bands I := by induction I <;> simp_all

theorem before_iff : c.Before d ↔ -|(c.size:ℤ) - d.size| ≤ c.center - d.center := by
  simp [Column.Before,Column.center,Column.high,abs_eq_max_neg]
  omega

theorem admissible_iff : Admissible I ↔ I.Pairwise Column.Before :=
  ⟨List.Pairwise.imp fun e ↦ before_iff.mpr e,List.Pairwise.imp fun e ↦ before_iff.mp e⟩

theorem admissible_cons : Admissible (c :: I) ↔ (∀ d ∈ I, c.Before d) ∧ Admissible I := by
  rw [admissible_iff,List.pairwise_cons,admissible_iff]

theorem admissible_append : Admissible (I ++ J) ↔
    Admissible I ∧ Admissible J ∧ ∀ c ∈ I, ∀ d ∈ J, c.Before d := by
  rw [admissible_iff,List.pairwise_append,admissible_iff,admissible_iff]

theorem Column.Before.inversion (h : c.Before d) (he : c.center < d.center) :
    c.Contains d ∨ d.Contains c := by
  simp only [Column.Contains,Column.Before,Column.center] at *
  omega

structure Reorder (I J : Columns) : Prop where
  same : Congruent I J
  perm : (bands I).Perm (bands J)

namespace Reorder

theorem refl (I : Columns) : Reorder I I := ⟨Congruent.refl _,List.Perm.refl _⟩
theorem symm (h : Reorder I J) : Reorder J I := ⟨h.same.symm,h.perm.symm⟩
theorem trans (h : Reorder I J) (g : Reorder J K) : Reorder I K :=
  ⟨h.same.trans g.same,h.perm.trans g.perm⟩

theorem cons (h : Reorder I J) (c : Column) : Reorder (c :: I) (c :: J) :=
  ⟨h.same.cons c,h.perm.cons c.band⟩
theorem right (h : Reorder I J) (K : Columns) : Reorder (I ++ K) (J ++ K) :=
  ⟨h.same.right K,by rw [bands_append,bands_append]; exact h.perm.append_right _⟩
theorem left (h : Reorder I J) (K : Columns) : Reorder (K ++ I) (K ++ J) :=
  ⟨h.same.left K,by rw [bands_append,bands_append]; exact h.perm.append_left _⟩

theorem find (h : Reorder I J) (hc : c ∈ J) : ∃ d ∈ I, d.band = c.band := by
  have : c.band ∈ bands J := List.mem_map_of_mem hc
  exact List.mem_map.mp (h.perm.mem_iff.mpr this)

theorem every (h : Reorder I J) {P : Column → Prop} (hp : ∀ i j : Column, i.low = j.low →
    i.high = j.high → P i → P j) (hi : ∀ c ∈ I, P c) : ∀ c ∈ J, P c := by
  intro c hc
  obtain ⟨d,hd,e⟩ := h.find hc
  exact hp d c (congrArg Band.lo e) (congrArg Band.hi e) (hi d hd)

theorem before (h : Reorder I J) (hi : ∀ d ∈ I, c.Before d) : ∀ d ∈ J, c.Before d :=
  h.every (fun i j e f g ↦ by simp only [Column.Before,e,f] at g ⊢; exact g) hi

theorem center (h : Reorder I J) (hi : ∀ d ∈ I, d.center ≤ c.center) : ∀ d ∈ J, d.center ≤ c.center :=
  h.every (fun i j e f g ↦ by simp only [Column.center,e,f] at g ⊢; exact g) hi

end Reorder

theorem Exchange.reorder (h : Exchange c d f) : Reorder [c,d] [d.turn,f] :=
  ⟨h.move,by simpa [h.band] using List.Perm.swap d.band c.band []⟩

theorem Inside.swap (hi : Inside [c,d]) (h : c.Contains d ∨ d.Contains c) :
    ∃ e f, e.band = d.band ∧ f.band = c.band ∧ Reorder [c,d] [e,f] := by
  rcases h with h|h
  · obtain ⟨f,hf⟩ := hi.big_first h
    exact ⟨d.turn,f,d.turn_band,hf.band,hf.reorder⟩
  obtain ⟨e,he⟩ := hi.big_last h
  exact ⟨e,c.turn,he.band,c.turn_band,he.reverse.reorder.symm⟩

/-! ## Any nonzero induction in the mediocre range admits a weakly fair order -/

theorem Column.band_eq (h : c.band = d.band) :
    c.low = d.low ∧ c.high = d.high ∧ c.center = d.center := by
  have hl : c.low = d.low := congrArg Band.lo h
  have ht : c.high = d.high := congrArg Band.hi h
  exact ⟨hl,ht,by rw [Column.center,hl,ht]; rfl⟩

namespace Reorder

variable {α : Type} [LinearOrder α] (w : Band → α)

def Descending (I : Columns) := I.Pairwise fun a b ↦ w b.band ≤ w a.band

variable (invert : ∀ {c d : Column}, c.Before d → w c.band < w d.band →
  c.Contains d ∨ d.Contains c)
include invert

theorem insert (hi : Inside (c :: I)) (ha : Admissible (c :: I)) (hf : Descending w I) :
    ∃ J, Descending w J ∧ Admissible J ∧ Reorder (c :: I) J := by
  induction I generalizing c with
  | nil => exact ⟨[c],by simp [Descending],ha,Reorder.refl _⟩
  | cons d I ih =>
    obtain ⟨hd,hh⟩ := List.pairwise_cons.mp hf
    obtain ⟨hs,hj⟩ := admissible_cons.mp ha
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hu,hv⟩ := admissible_cons.mp hj
    by_cases h : w d.band ≤ w c.band
    · exact ⟨_,List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
        ⟨h,fun i hi ↦ (hd i hi).trans h⟩,hf⟩,ha,Reorder.refl _⟩
    have hi' : Inside [c,d] := Inside.left (J := I) hi
    have hn := invert hc (lt_of_not_ge h)
    obtain ⟨e,f,he,hf',hs⟩ := hi'.swap hn
    obtain ⟨h₁,h₂,_⟩ := Column.band_eq he
    obtain ⟨h₃,h₄,_⟩ := Column.band_eq hf'
    have ht' : Admissible (f :: I) := admissible_cons.mpr
      ⟨by simpa [Column.Before,h₃,h₄] using ht,hv⟩
    have hm : Reorder (c :: d :: I) (e :: f :: I) := hs.right I
    obtain ⟨J,hJ,ha',hr⟩ := ih (hm.same.inside hi).tail ht' hh
    refine ⟨e :: J,List.pairwise_cons.mpr ⟨?_,hJ⟩,admissible_cons.mpr ⟨hr.before ?_,ha'⟩,
      hm.trans (hr.cons _)⟩
    · intro i hi
      obtain ⟨j,hj,hji⟩ := hr.find hi
      rw [← hji,he]
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [hf']
        exact (lt_of_not_ge h).le
      exact hd j hj
    · rw [List.forall_mem_cons]
      exact ⟨by simp only [Column.Before,h₁,h₂,h₃,h₄]; unfold Column.Contains at hn; omega,
        by simpa [Column.Before,h₁,h₂] using hu⟩

theorem sort (hi : Inside I) (ha : Admissible I) :
    ∃ J, Descending w J ∧ Admissible J ∧ Reorder I J := by
  induction I with
  | nil => exact ⟨[],by simp [Descending],ha,Reorder.refl _⟩
  | cons c I ih =>
    obtain ⟨hc,ha⟩ := admissible_cons.mp ha
    obtain ⟨J,hJ,hA,hr⟩ := ih hi.tail ha
    obtain ⟨K,hK,hB,hk⟩ := insert w invert ((hr.cons c).same.inside hi)
      (admissible_cons.mpr ⟨hr.before hc,hA⟩) hJ
    exact ⟨K,hK,hB,(hr.cons _).trans hk⟩

end Reorder

theorem place (hi : Inside (c :: I)) (ha : ∀ d ∈ I, c.Before d) (hf : Fair I) :
    ∃ J, Fair J ∧ Reorder (c :: I) J := by
  obtain ⟨J,hJ,_,hr⟩ := Reorder.insert (fun b ↦ b.lo+b.hi) Column.Before.inversion
    hi (admissible_cons.mpr ⟨ha,hf.admissible⟩) hf
  exact ⟨J,hJ,hr⟩

theorem fair_order (hi : Inside I) (ha : Admissible I) : ∃ J, Fair J ∧ Reorder I J := by
  obtain ⟨J,hJ,_,hr⟩ := Reorder.sort (fun b ↦ b.lo+b.hi) Column.Before.inversion hi ha
  exact ⟨J,hJ,hr⟩

theorem presentation (hs : Signature I p q) (ha : Admissible I) (h : Induces G I X)
    (hn : Nontrivial X.V) : Presentation G X := by
  obtain ⟨J,hJ,hr⟩ := fair_order (Live.inside ⟨p,q,G,X,hs,h,hn⟩) ha
  exact ⟨hn,J,hr.same.same.signature hs,hJ,(hr.same.same.iff hs).mp h⟩

theorem unitary_induction (hs : Signature I p q) (ha : Admissible I) (h : Induces G I X)
    (hn : Nontrivial X.V) :
    X.IsHarishChandra ∧ X.IsIrreducible ∧ X.IsUnitarizable G.context.conjugation := by
  obtain ⟨hc,hi⟩ := External.mediocre hs ha h hn
  exact ⟨hc,hi,(presentation hs ha h hn).unitary⟩

/-! ## Sliding a containing column in either direction -/

def excess (I : Columns) : ℤ := upper I - (lower I : ℤ)
@[simp] theorem excess_nil : excess [] = 0 := by simp [excess]
@[simp] theorem excess_cons (c : Column) (I : Columns) :
    excess (c :: I) = c.r - (c.s:ℤ) + excess I := by simp [excess]; omega
@[simp] theorem excess_append (I J : Columns) : excess (I ++ J) = excess I + excess J := by
  simp [excess]; omega
@[simp] theorem excess_turn (I : Columns) : excess (turn I) = -excess I := by simp [excess]

def Encloses (c : Column) (I : Columns) := ∀ d ∈ I, c.Contains d
def Travel (c : Column) (I : Columns) (f : Column) :=
  f.band = c.band ∧ (f.s:ℤ) = c.s - excess I

theorem Encloses.same (h : Encloses c I) (hf : f.band = c.band) : Encloses f I := by
  obtain ⟨hl,hh,_⟩ := Column.band_eq hf
  simpa only [Encloses,Column.Contains,hl,hh] using h

theorem Travel.unique (h : Travel c I f) (g : Travel c I e) : f = e := by
  obtain ⟨hl,hh,_⟩ := Column.band_eq (h.1.trans g.1.symm)
  have hs : f.s = e.s := by have := h.2; have := g.2; omega
  have hr : f.r = e.r := by simp only [Column.high,Column.size,Nat.cast_add] at hh; omega
  cases f; cases e
  simp_all

theorem slide_right (hi : Inside (c :: I)) (h : Encloses c I) :
    ∃ f, Travel c I f ∧ Congruent (c :: I) (turn I ++ [f]) := by
  induction I generalizing c with
  | nil => exact ⟨c,⟨rfl,by simp⟩,Congruent.refl _⟩
  | cons d I ih =>
    obtain ⟨f,hf⟩ := (Inside.left (I := [c,d]) (J := I) hi).big_first (h d (by simp))
    have hm : Congruent (c :: d :: I) (d.turn :: f :: I) := hf.move.right I
    have h' : Encloses c I := fun i h' ↦ h i (List.mem_cons_of_mem _ h')
    obtain ⟨g,⟨hg,hs⟩,he⟩ := ih (hm.inside hi).tail (h'.same hf.band)
    refine ⟨g,⟨hg.trans hf.band,?_⟩,hm.trans (he.cons _)⟩
    have := hf.second
    rw [excess_cons]
    omega

theorem slide_left (hi : Inside (I ++ [c])) (h : Encloses c I) :
    ∃ f, Travel c I f ∧ Congruent (I ++ [c]) (f :: turn I) := by
  induction I with
  | nil => exact ⟨c,⟨rfl,by simp⟩,Congruent.refl _⟩
  | cons d I ih =>
    obtain ⟨f,⟨hf,hs⟩,he⟩ := ih hi.tail (fun i hi ↦ h i (List.mem_cons_of_mem _ hi))
    have hm : Congruent ((d :: I) ++ [c]) (d :: f :: turn I) := he.cons d
    have hn := Inside.left (I := [d,f]) (J := turn I) (hm.inside hi)
    obtain ⟨g,hg⟩ := hn.big_last (h.same hf d (by simp))
    refine ⟨g,⟨hg.band.trans hf,?_⟩,hm.trans (hg.reverse.move.symm.right _)⟩
    have := hg.second
    rw [excess_cons]
    omega

theorem Travel.right (hf : Travel c I f) (hi : Inside (c :: I)) (h : Encloses c I) :
    Congruent (c :: I) (turn I ++ [f]) := by
  obtain ⟨e,he,hm⟩ := slide_right hi h
  rwa [hf.unique he]

theorem Travel.left (hf : Travel c I f) (hi : Inside (I ++ [c])) (h : Encloses c I) :
    Congruent (I ++ [c]) (f :: turn I) := by
  obtain ⟨e,he,hm⟩ := slide_left hi h
  rwa [hf.unique he]

end Upq.Aq

end
