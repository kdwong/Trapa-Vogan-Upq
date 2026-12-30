import Upq.Aq.LocalExchange

/-! # A consecutive segment of an ordered Levi subgroup -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}

section
variable {m n : ℕ} {U V : Columns}

theorem Same.among (h : Same I J) (hi : Admissible I) (hj : Admissible J)
    (hn : 0 < upper I + lower I) (U V : Columns) : Same (U ++ I ++ V) (U ++ J ++ V) := by
  refine ⟨by simp [h.top],by simp [h.bot],?_⟩
  intro p q G X hs
  obtain ⟨H⟩ := Upq.External.standardPair (upper I) (lower I)
  have he (D : Columns) := consecutive (I := D) G H U V hn (by simpa [add_assoc] using hs.1) (by simpa [add_assoc] using hs.2)
  have he₁ : Signature I (upper I) (lower I) := ⟨rfl,rfl⟩
  rw [he _ he₁ hi X,he _ (h.signature he₁) hj X]
  exact exists_congr fun _ ↦ and_congr_left' ((h.shift _).iff (he₁.shift _))

def Live (I : Columns) : Prop := ∃ (p q : ℕ) (G : UnitaryPair p q) (X : Representations.{0} G.pair),
  Signature I p q ∧ Induces G I X ∧ Nontrivial X.V

def Inside (I : Columns) : Prop := ∃ U V, Live (U ++ I ++ V)

theorem Live.replace (h : Live I) (he : Same I J) : Live J := by
  obtain ⟨p,q,G,X,hs,hx,hn⟩ := h
  exact ⟨p,q,G,X,he.signature hs,(he.iff hs).mp hx,hn⟩

theorem Inside.replace (h : Inside I) (he : Same I J)
    (hi : Admissible I) (hj : Admissible J) (hn : 0 < upper I + lower I) : Inside J := by
  obtain ⟨U,V,h⟩ := h
  exact ⟨U,V,h.replace (he.among hi hj hn U V)⟩

theorem Inside.part (h : Inside (U ++ I ++ V)) : Inside I := by
  obtain ⟨A,B,h⟩ := h
  exact ⟨A ++ U,V ++ B,by simpa [List.append_assoc] using h⟩
end

section
/-! ## Allowed local moves inside a nonzero induction -/

variable {U V : Columns}

theorem Inside.live (h : Inside I) (ha : Admissible I) (hn : 0 < upper I + lower I) :
    Live I := by
  obtain ⟨U,V,p,q,G,X,hs,hx,hx'⟩ := h
  obtain ⟨H⟩ := Upq.External.standardPair (upper I) (lower I)
  have he (D : Columns) := consecutive (I := D) G H U V hn (by simpa [add_assoc] using hs.1)
    (by simpa [add_assoc] using hs.2)
  have ht : Signature I (upper I) (lower I) := ⟨rfl,rfl⟩
  obtain ⟨Z,hz,hzY⟩ := (he _ ht ha X).mp hx
  have hz' := hzY.nontrivial hx'
  obtain ⟨Y,⟨T⟩,hy⟩ := det_twist H Z (rank V)
  have hy' := (hy (ht.shift _)).mp hz
  rw [shift_twice,add_neg_cancel,shift_zero] at hy'
  exact ⟨_,_,H,Y,ht,hy',T.e.symm.injective.nontrivial⟩

theorem Live.inside (h : Live I) : Inside I := ⟨[],[],by simpa⟩
theorem Inside.left (h : Inside (I ++ J)) : Inside I :=
  Inside.part (U := []) (V := J) h
theorem Inside.right (h : Inside (I ++ J)) : Inside J :=
  Inside.part (U := I) (V := []) (by simpa)
theorem Inside.tail (h : Inside (c :: J)) : Inside J := Inside.right (I := [c]) h

/-- Local equality with arbitrary exterior columns on either side. -/
def Congruent (I J : Columns) := ∀ U V, Same (U ++ I ++ V) (U ++ J ++ V)

namespace Congruent

theorem same (h : Congruent I J) : Same I J := by simpa using h [] []
theorem symm (h : Congruent I J) : Congruent J I := fun _ _ ↦ (h _ _).symm
theorem refl (I : Columns) : Congruent I I := fun _ _ ↦ Same.refl _
theorem trans (h : Congruent I J) (g : Congruent J K) : Congruent I K :=
  fun _ _ ↦ (h _ _).trans (g _ _)
theorem more (h : Congruent I J) (A B : Columns) :
    Congruent (A ++ I ++ B) (A ++ J ++ B) := by
  intro U V
  simpa only [List.append_assoc] using h (U ++ A) (B ++ V)
theorem left (h : Congruent I J) (U : Columns) : Congruent (U ++ I) (U ++ J) := by
  simpa using h.more U []
theorem right (h : Congruent I J) (V : Columns) : Congruent (I ++ V) (J ++ V) := h.more [] V
theorem cons (h : Congruent I J) (c : Column) : Congruent (c :: I) (c :: J) := h.left [c]

theorem inside (h : Congruent I J) (hi : Inside I) : Inside J := by
  obtain ⟨U,V,hu⟩ := hi
  exact ⟨U,V,hu.replace (h _ _)⟩

end Congruent

theorem two_pos (c d : Column) : 0 < upper [c,d] + lower [c,d] := by
  have := c.pos
  simp [upper,lower]
  omega

theorem Exchange.move (h : Exchange c d f) : Congruent [c,d] [d.turn,f] :=
  h.same.among (Two.admissible.mpr (.inr h.inside.2)) (Two.admissible.mpr (.inl h.reverse.inside.1))
    (two_pos c d)

theorem Fusion.move (h : Fusion c d e f) : Congruent [c,d] [e,f] :=
  h.same.among (Two.admissible.mpr (.inl h.bot.le))
    (Two.admissible.mpr (.inr (by rw [h.ends.1,h.ends.2]; exact h.top.le))) (two_pos c d)

theorem Inside.allowed (h : Inside [c,d]) (hn : c.Contains d ∨ d.Contains c) :
    (c.r ≥ d.s ∧ c.s ≥ d.r) ∨ (d.r ≥ c.s ∧ d.s ≥ c.r) := by
  have ha : Admissible [c,d] := Two.admissible.mpr
    (hn.elim (fun ht ↦ .inr ht.2) (fun ht ↦ .inl ht.1))
  obtain ⟨_,_,_,_,hs,hx,hx'⟩ := h.live ha (two_pos c d)
  exact Two.allowed (two_rectangles hs ha hx) hx' hn.symm

theorem exchange_exists (h : c.Contains d) (hs : d.s ≤ c.r) (hr : d.r ≤ c.s) :
    ∃ f, Exchange c d f := by
  have := c.pos
  exact ⟨⟨c.r+d.r-d.s,c.s+d.s-d.r,c.low,by omega⟩,h,hs,hr,rfl,by dsimp; omega,by dsimp; omega⟩

theorem Inside.big_first (hi : Inside [c,d]) (h : c.Contains d) :
    ∃ f, Exchange c d f := by
  have := hi.allowed (.inl h)
  apply exchange_exists h <;> simp only [Column.Contains,Column.high,Column.size,Nat.cast_add] at h <;> omega

theorem Inside.big_last (hi : Inside [d,c]) (h : c.Contains d) :
    ∃ f, Exchange c d f := by
  have := hi.allowed (.inr h)
  apply exchange_exists h <;> simp only [Column.Contains,Column.high,Column.size,Nat.cast_add] at h <;> omega
end

end Upq.Aq

end
