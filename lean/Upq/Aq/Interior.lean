import Upq.Aq.Slide

/-! # Composing reversible moves without assumptions on intermediate ranks

A containing string can be moved across an entire sublist if one end
of the operation occurs in a nonzero induction. This hypothesis can
be propagated from either end of a sequence of moves. -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular

section
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}

def Link (I J : Columns) : Prop := Inside I ∨ Inside J → Congruent I J

theorem Congruent.link (h : Congruent I J) : Link I J := fun _ ↦ h

namespace Link

theorem refl (I : Columns) : Link I I := (Congruent.refl I).link
theorem symm (h : Link I J) : Link J I := fun hi ↦ (h hi.symm).symm

theorem trans (h : Link I J) (g : Link J K) : Link I K := by
  rintro (hi|hk)
  · have hf := h (.inl hi)
    exact hf.trans (g (.inl (hf.inside hi)))
  have hf := g (.inr hk)
  exact (h (.inr (hf.symm.inside hk))).trans hf

theorem more (h : Link I J) (U V : Columns) : Link (U ++ I ++ V) (U ++ J ++ V) :=
  fun hi ↦ (h (hi.imp Inside.part Inside.part)).more U V

theorem left (h : Link I J) (U : Columns) : Link (U ++ I) (U ++ J) := by
  simpa using h.more U []

theorem right (h : Link I J) (V : Columns) : Link (I ++ V) (J ++ V) := h.more [] V

theorem cons (h : Link I J) (c : Column) : Link (c :: I) (c :: J) := h.left [c]

theorem same (h : Link I J) (a : ℤ) (hs : Signature I p q) (ht : Signature J p q)
    (hn : Nontrivial X.V) :
    Induces G (shift a I) X ↔ Induces G (shift a J) X := by
  obtain ⟨Y,⟨T⟩,hy⟩ := det_twist G X (-a)
  have hn' := T.e.symm.injective.nontrivial
  have h₁ := hy (hs.shift a)
  have h₂ := hy (ht.shift a)
  rw [shift_twice,neg_add_cancel,shift_zero] at h₁ h₂
  rw [h₁,h₂]
  constructor
  · intro hi
    have he := h (.inl (Live.inside ⟨p,q,G,Y,hs,hi,hn'⟩))
    exact (he.same.iff hs).mp hi
  · intro hj
    have he := h (.inr (Live.inside ⟨p,q,G,Y,ht,hj,hn'⟩))
    exact (he.same.iff hs).mpr hj

end Link

theorem Travel.reverse (h : Travel c I f) : Travel f (turn I) c := by
  have := h.2
  exact ⟨h.1.symm,by rw [excess_turn]; omega⟩

theorem Encloses.turn (h : Encloses c I) : Encloses c (Aq.turn I) := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  simpa [Column.Contains] using h i hi

theorem Travel.pass (hf : Travel c I f) (h : Encloses c I) :
    Link (c :: I) (turn I ++ [f]) := by
  rintro (hi|hi)
  · exact hf.right hi h
  simpa only [turn_turn] using (hf.reverse.left hi (h.turn.same hf.1)).symm

theorem Travel.cross (hf : Travel c I f) (h : Encloses c I) :
    Link (I ++ [c]) (f :: turn I) := by
  simpa only [turn_turn] using (hf.reverse.pass (h.turn.same hf.1)).symm

section
/-! ## Appending a pure upper string containing all the other entries

In common integral coordinates, adding k to each entry converts the
list into the integral coordinates of the group. The shift of the
coefficient system is consequently 2k + 1 - (p+q). -/

variable {k : ℤ} {w : Column}

def originAt (p q : ℕ) (k : ℤ) : ℤ := 2*k+1-p-q

theorem originAt_start (p q : ℕ) (t : ℤ) :
    originAt p q ((p:ℤ)-t) = origin p q-t*2 := by unfold originAt origin; omega

def Produces (G : UnitaryPair p q) (I : Columns) (D : Rows) (k : ℤ) : Prop :=
  ∃ X, Induces G (shift k I) X ∧ Represents G X D (originAt p q k)

structure Square (q : ℕ) (I : Columns) : Prop where
  sig : Signature I q q
  adm : Admissible I

structure Cover (p q : ℕ) (I : Columns) (w : Column) (k : ℤ) : Prop where
  pure : w.s = 0
  count : q + w.r = p
  low : w.low+k = q
  contains : Encloses w I

/-- The representation theoretic definition of realization. -/
structure Gives (D : Rows) (I : Columns) : Prop extends Square D.card I where
  labels : entries I = endpoints D
  big : ∀ {p q : ℕ} {w : Column} {k : ℤ}, D.card = q → Cover p q I w k →
    ∀ H : UnitaryPair p q, Produces H (I ++ [w]) D k

/-- Independence of the containing upper string. It will follow from
the compact character calculation of Section 23. -/
def Uniform : Prop :=
  ∀ {D : Rows} {I : Columns} {p q : ℕ} {w : Column} {k : ℤ} {G : UnitaryPair p q},
    D.card = q → Square q I → entries I = endpoints D → Cover p q I w k →
    Produces G (I ++ [w]) D k → Gives D I

theorem Cover.signature (h : Cover p q I w k) (hi : Signature I q q) :
    Signature (I ++ [w]) p q := by
  simp [Signature,hi.1,hi.2,h.pure,h.count]

theorem Cover.admissible (h : Cover p q I w k) (ha : Admissible I) :
    Admissible (I ++ [w]) := by
  refine admissible_append.mpr ⟨ha,by simp [Admissible],?_⟩
  intro c hc d hd
  obtain rfl := List.mem_singleton.mp hd
  exact .inl (h.contains _ hc).1

theorem Column.band_entries (c : Column) : c.band.labels = c.entries := by
  have h : c.band.length = c.size := by
    have := c.band.cast_length
    change (c.band.length:ℤ) = c.high-c.low+1 at this
    rw [Column.high] at this
    omega
  rw [Band.labels,h]
  rfl

theorem bands_entries (I : Columns) :
    ((bands I : List Band) : Multiset Band).bind Band.labels = entries I := by
  induction I with
  | nil => simp
  | cons c I ih =>
    change (c.band ::ₘ (bands I : Multiset Band)).bind Band.labels = _
    rw [Multiset.cons_bind,Column.band_entries,ih,entries_cons]

theorem Reorder.labels (h : Reorder I J) : entries I = entries J := by
  rw [← bands_entries,← bands_entries,Multiset.coe_eq_coe.mpr h.perm]

theorem Gives.reorder (hg : Gives D I) (h : Reorder I J) (ha : Admissible J) :
    Gives D J := by
  refine ⟨⟨h.same.same.signature hg.sig,ha⟩,h.labels.symm.trans hg.labels,?_⟩
  intro p q w k hq hw H
  have hi : Cover p q I w k := ⟨hw.pure,hw.count,hw.low,h.symm.every
    (P := w.Contains) (by unfold Column.Contains; intros; omega) hw.contains⟩
  obtain ⟨X,hx,hD⟩ := hg.big hq hi H
  exact ⟨X,(((h.same.right [w]).same.shift k).iff ((hi.signature (hq ▸ hg.sig)).shift k)).mp hx,hD⟩

theorem Produces.live (h : Produces G I D k) (hs : Signature I p q) : Live I := by
  obtain ⟨X,hx,hD⟩ := h
  have hn := HC_nonzero hD.nontrivial
  obtain ⟨Y,⟨T⟩,hy⟩ := det_twist G X (-k)
  have ht := (hy (hs.shift k)).mp hx
  rw [shift_twice,neg_add_cancel,shift_zero] at ht
  exact ⟨_,_,G,Y,hs,ht,T.e.symm.injective.nontrivial⟩
end
end

section
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}
variable {t : ℤ}

/-! ## The two exterior strings in integral coordinates -/

structure Wings (p q : ℕ) (t : ℤ) (J : Columns) where
  m : ℕ
  large : q < m
  low : ∀ c ∈ J, t+q-p-m < c.low
  high : ∀ c ∈ J, c.high < t+m-1

namespace Wings

theorem exists_size (p q : ℕ) (t : ℤ) (J : Columns) :
    ∃ b : ℕ, ∀ m ≥ b, q < m ∧ ∀ c ∈ J, t+q-p-m < c.low ∧ c.high < t+m-1 := by
  induction J with
  | nil => exact ⟨q+1,fun _ _ ↦ ⟨by omega,by simp⟩⟩
  | cons c J ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+(t+q-p-c.low+1).toNat+(c.high-t+2).toNat,fun m hm ↦ ?_⟩
    obtain ⟨h₁,h₂⟩ := hb m (by omega)
    exact ⟨h₁,List.forall_mem_cons.mpr ⟨by omega,h₂⟩⟩

theorem exists_for (p q : ℕ) (t : ℤ) (J : Columns) : Nonempty (Wings p q t J) := by
  obtain ⟨b,hb⟩ := exists_size p q t J
  obtain ⟨h₁,h₂⟩ := hb b le_rfl
  exact ⟨b,h₁,fun _ h ↦ (h₂ _ h).1,fun _ h ↦ (h₂ _ h).2⟩

variable (R : Wings p q t J)
theorem pos : 0 < R.m+0 := by have := R.large; omega

def E : Column := outside R.m 0 R.pos t
def L : Column := outside R.m 0 R.pos (t+q-p-R.m)
def W : Column := outside (p+2*R.m-q) 0 (by have := R.large; omega) (t+q-p-R.m)

@[simp] theorem E_low : R.E.low = t := rfl
@[simp] theorem E_high : R.E.high = t+R.m-1 := by simp [E,outside,Column.high,Column.size]
@[simp] theorem L_low : R.L.low = t+q-p-R.m := rfl
@[simp] theorem L_high : R.L.high = t+q-p-1 := by simp [L,outside,Column.high,Column.size]
@[simp] theorem W_low : R.W.low = t+q-p-R.m := rfl
@[simp] theorem W_high : R.W.high = t+R.m-1 := by
  have := R.large
  simp only [W,outside,Column.high,Column.size]
  omega

theorem cover : Cover (p+2*R.m) q J R.W (p-t+R.m) := by
  have := R.large
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [W,outside]; omega
  · rw [R.W_low]; omega
  · intro c hc
    rw [Column.Contains,R.W_low,R.W_high]
    exact ⟨(R.low _ hc).le,(R.high _ hc).le⟩

theorem surroundings (hs : Signature I p q) :
    shift ((p:ℤ)-t+R.m) (R.E :: I ++ [R.L]) =
    surround R.m 0 R.pos (-(q:ℤ)) (shift ((p:ℤ)-t) I) := by
  rw [surround,rank_shift,hs.rank_eq,shift_twice]
  rw [show ((↑(R.m+0:ℕ):ℤ) + (p-t)) = p-t+R.m by omega]
  simp only [shift,List.map_append,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  simp [E,L,outside,Column.shift]
  omega

end Wings

theorem Gives.inside (h : Gives D I) : Inside I := by
  obtain ⟨R⟩ := Wings.exists_for 0 D.card 0 I
  obtain ⟨H⟩ := Upq.External.standardPair (0+2*R.m) D.card
  exact Inside.left ((h.big rfl R.cover H).live (R.cover.signature h.sig)).inside

theorem Gives.sort (h : Gives D I) : ∃ J, Fair J ∧ Reorder I J ∧ Gives D J := by
  obtain ⟨J,hJ,hR⟩ := fair_order h.inside h.adm
  exact ⟨J,hJ,hR,h.reorder hR hJ.admissible⟩

/-! ## The induction on the remaining columns -/

theorem Represents.transfer {p' : ℕ} {H : UnitaryPair p' q} {V : Representations.{0} H.pair}
    (h : Represents G X D r) (e : (W H V).Change (W G X) 0) : Represents H V D r := by
  refine ⟨h.1,fun A ha ↦ ?_⟩
  obtain ⟨U⟩ := h.2 _ ha
  exact ⟨(e.adjust r).transport U⟩

namespace Wings

variable (R : Wings p q t J) (G : UnitaryPair p q)
    (H : UnitaryPair (p+2*R.m) q)

theorem sig (hs : Signature I p q) : Signature (R.E :: I ++ [R.L]) (p+2*R.m) q := by
  simp [Signature,hs.1,hs.2,E,L,outside]
  omega

theorem extend_iff (hs : Signature I p q) (ha : Admissible I) (hn : 0 < p+q) :
    Produces G I D (p-t) ↔ Produces H (R.E :: I ++ [R.L]) D (p-t+R.m) := by
  have he : originAt (p+2*R.m) q (p-t+R.m) = originAt p q (p-t) := by
    unfold originAt
    omega
  have hstage (Y : Representations.{0} H.pair) (hy : Nontrivial Y.V) :=
    surround_iff G (-(q:ℤ)) hn R.pos (H := H) rfl rfl (hs.shift ((p:ℤ)-t)) (ha.shift _) hy
  unfold Produces
  rw [R.surroundings hs,he]
  constructor
  · rintro ⟨X,hx,hd⟩
    have hx' := HC_nonzero hd.nontrivial
    obtain ⟨Y,hy⟩ := extension_exists (-(q:ℤ)) hn R.pos G H X
    have hY : UpperExtension G H X Y := ⟨hn,R.pos,hy⟩
    obtain ⟨e⟩ := hY.coefficients
    have hD := hd.transfer e
    exact ⟨Y,(hstage Y (HC_nonzero hD.nontrivial)).mpr ⟨X,hx',hx,hy⟩,hD⟩
  rintro ⟨Y,hy,hd⟩
  obtain ⟨X,_,hx,hY⟩ := (hstage Y (HC_nonzero hd.nontrivial)).mp hy
  have hY' : UpperExtension G H X Y := ⟨hn,R.pos,hY⟩
  obtain ⟨e⟩ := hY'.coefficients
  exact ⟨X,hx,hd.transfer (e.symm.cast neg_zero)⟩

theorem result (hs : Signature I p q) (ha : Admissible I) (hn : 0 < p+q)
    (hj : Signature J q q) (h : Link (R.E :: I ++ [R.L]) (J ++ [R.W])) :
    Produces G I D (p-t) ↔ Produces H (J ++ [R.W]) D (p-t+R.m) := by
  rw [R.extend_iff G H hs ha hn]
  apply exists_congr
  intro Y
  exact and_congr_left fun hd ↦ h.same _ (R.sig hs) (R.cover.signature hj) (HC_nonzero hd.nontrivial)

theorem produce (hg : Gives D J) (hq : D.card = q)
    (hs : Signature I p q) (ha : Admissible I) (hn : 0 < p+q)
    (h : Link (R.E :: I ++ [R.L]) (J ++ [R.W])) :
    Produces G I D (p-t) := by
  obtain ⟨H⟩ := Upq.External.standardPair (p+2*R.m) q
  exact (R.result G H hs ha hn (hq ▸ hg.sig) h).mpr (hg.big hq R.cover H)

theorem restore (hu : Uniform) (hq : D.card = q)
    (hs : Signature I p q) (ha : Admissible I) (hn : 0 < p+q)
    (hj : Square q J) (hl : entries J = endpoints D)
    (h : Link (R.E :: I ++ [R.L]) (J ++ [R.W]))
    (hi : Produces G I D (p-t)) : Gives D J := by
  obtain ⟨H⟩ := Upq.External.standardPair (p+2*R.m) q
  exact hu hq hj hl R.cover ((R.result G H hs ha hn hj.sig h).mp hi)

end Wings
end

end Upq.Aq

end
