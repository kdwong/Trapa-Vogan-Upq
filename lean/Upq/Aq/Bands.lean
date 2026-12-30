import Upq.Aq.Separation

/-! # Exact intervals with their two signs -/

namespace Upq.Aq
open Angular Angular.Opposition Multiset

structure Band where
  lo : ℤ
  hi : ℤ
  ok : lo ≤ hi
  deriving DecidableEq

def Band.up (c : Band) : Band := ⟨c.lo+1,c.hi+1,by have := c.ok; omega⟩
def Band.flip (c : Band) : Band := ⟨-c.hi,-c.lo,neg_le_neg c.ok⟩
def Band.grow (c : Band) : Band := ⟨c.lo-1,c.hi,by have := c.ok; omega⟩
def Band.point (x : ℤ) : Band := ⟨x,x,le_rfl⟩

@[simp] theorem Band.flip_flip (c : Band) : c.flip.flip = c := by simp [flip]

def Forward (D : Rows) (c : Band) := polynomial D c.lo ∧ Extent D c.lo c.hi
def Reverse (D : Rows) (c : Band) := polynomial (dual D) (-c.hi) ∧ ReverseExtent D c.lo c.hi
def Higher (c d : Band) := d.lo < c.lo ∧ d.hi + 2 ≤ c.hi
def Above (c d : Band) := d.lo < c.lo ∧ d.hi < c.hi
def Separated (I : List Band) := I.Pairwise Higher
def Prescribed (D : Rows) (I : List Band) := ∀ c ∈ I, Reverse D c

/-- The three sign conclusions of the exterior quotient. Only
nonempty chains are needed in the simultaneous prescription. -/
def ExteriorSigns : Prop :=
  ∀ {D S : Rows} {t x : ℤ}, positive D → polynomial D t → t ≤ x → Step D t x S →
    positive S ∧ polynomial S (t+1) ∧ polynomial (dual S) (-(x+1))

variable {D S R : Rows} {c d : Band} {I : List Band}

theorem Higher.above (h : Higher c d) : Above c d := ⟨h.1,by have := h.2; omega⟩

theorem Forward.flip (h : Forward D c) : Reverse (dual D) c.flip := by
  simpa [Forward,Reverse,Band.flip,ReverseExtent] using h

theorem Reverse.flip (h : Reverse D c) : Forward (dual D) c.flip := h

theorem Forward.across (h : Forward D c) (hp : positive D) : Across D c.lo c.hi :=
  Opposition.across hp h.1 h.2

theorem Reverse.across (h : Reverse D c) (hp : positive D) : Across D c.lo c.hi :=
  reverse_across hp h.1 h.2

theorem Reverse.start (h : Reverse D c) (hs : ExteriorSigns) (hp : positive D) :
    polynomial D c.lo := by
  obtain ⟨S,hm⟩ := h.flip.2.move
  have ha := hs ((dual_positive D).mpr hp) h.1 c.flip.ok hm
  have hb := hs ((dual_positive S).mpr ha.1) ha.2.2
    (neg_le_neg (add_le_add_left c.flip.ok 1)) hm.inverse
  simp only [Band.flip,dual_dual] at hb
  rw [show -(-c.lo+1)+1 = c.lo by omega] at hb
  intro n A ha
  exact hb.2.1 A ha

theorem Forward.stop (h : Forward D c) (hs : ExteriorSigns) (hp : positive D) :
    polynomial (dual D) (-c.hi) := h.flip.start hs ((dual_positive D).mpr hp)

theorem Forward.after (h : Forward D c) (hs : ExteriorSigns) (hp : positive D)
    (hm : Step D c.lo c.hi S) : positive S ∧ polynomial S (c.lo+1) ∧ Reverse S c.up := by
  obtain ⟨hp',ht',hg'⟩ := hs hp h.1 c.ok hm
  exact ⟨hp',ht',hg',hm.inverse.exact⟩

theorem separated_cons : Separated (c :: I) ↔ (∀ d ∈ I, Higher c d) ∧ Separated I :=
  List.pairwise_cons

theorem prescribed_cons : Prescribed D (c :: I) ↔ Reverse D c ∧ Prescribed D I := by
  simp [Prescribed]

end Upq.Aq
