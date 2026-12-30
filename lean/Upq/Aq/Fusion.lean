import Upq.Aq.SignedEuler
import Upq.Aq.DetShift
import Upq.Aq.Interchange

/-! # Three placements of the two rectangular partitions -/

noncomputable section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}

namespace Two
variable {c d : Column} {n m i j : ℕ}

theorem fits_base (h₁ : c.low = d.r) (h₂ : d.low = c.s)
    (h₃ : (c.r:ℤ)+d.r ≥ c.s+(d.s:ℤ)) :
    Fits c d ((d.r:ℤ)-d.s) ((c.s:ℤ)-c.r) := by
  have h : Aligned c d := by constructor <;> simp only [U₁,U₂] <;> omega
  refine ⟨h,?_,?_⟩
  · apply row_decreases (special h).l.dec (special h).k.dec
    intro i _ j _
    have := (special h).l.nonneg i
    have := (special h).k.nonneg j
    unfold V₁ V₂
    omega
  · intro i _
    simp [Term.lower,row,special,rect,V₁,V₂,U₁,U₂,h₁,h₂]
    omega

theorem fits_left (h₁ : U₁ c d ≤ 0) (h₂ : U₂ c d = 0) (hp : c.r ≤ d.s)
    (h₃ : -U₁ c d ≤ (d.r:ℤ)-c.s) (h₄ : V₁ c d = a) (h₅ : V₂ c d = a)
    (h₆ : a + U₁ c d = b) : Fits c d a b := by
  have h : Aligned c d := ⟨h₁,h₂.ge,.inr hp,.inl h₂,.inr (.inr (by omega))⟩
  refine ⟨h,?_,?_⟩
  · apply row_decreases (special h).l.dec (special h).k.dec
    intro i _ j _
    have := (special h).l.nonneg i
    have := (special h).k.nonneg j
    omega
  intro i _
  simp only [Term.lower,row,special,rect,h₂,h₄,h₅]
  split_ifs <;> omega

theorem fits_right (h₁ : U₁ c d = 0) (h₂ : 0 ≤ U₂ c d) (hp : d.r = c.s)
    (h₃ : U₂ c d ≤ (c.r:ℤ)-d.s) (h₄ : V₁ c d + U₂ c d = a) (h₅ : V₂ c d = b)
    (h₆ : b ≤ a) : Fits c d a b := by
  have h : Aligned c d := ⟨h₁.le,h₂,.inl h₁,.inr hp.le,.inr (.inl (by omega))⟩
  refine ⟨h,?_,?_⟩
  · apply row_decreases (special h).l.dec (special h).k.dec
    intro i hi j _
    have := (special h).k.nonneg j
    have hl : (special h).l.f i = U₂ c d := by simp [special,rect,hp,hi]
    omega
  intro i _
  simp only [Term.lower,row,special,rect,h₁]
  split_ifs <;> omega

end Two

section
variable {I J K : Columns} {c d e f : Column}

/-! ## Local equality of normalized inductions -/

/-- Equality is required also for vanishing inductions. -/
structure Same (I J : Columns) : Prop where
  top : upper I = upper J
  bot : lower I = lower J
  iff : ∀ {p q} {G : UnitaryPair p q} {X : Representations.{0} G.pair},
    Signature I p q → (Induces G I X ↔ Induces G J X)

namespace Same

theorem signature (h : Same I J) (hs : Signature I p q) : Signature J p q :=
  ⟨h.top.symm.trans hs.1,h.bot.symm.trans hs.2⟩

theorem refl (I : Columns) : Same I I := ⟨rfl,rfl,fun _ ↦ Iff.rfl⟩

theorem symm (h : Same I J) : Same J I := by
  refine ⟨h.top.symm,h.bot.symm,fun hs ↦ (h.iff ?_).symm⟩
  exact ⟨h.top.trans hs.1,h.bot.trans hs.2⟩

theorem trans (h : Same I J) (g : Same J K) : Same I K :=
  ⟨h.top.trans g.top,h.bot.trans g.bot,fun hs ↦ (h.iff hs).trans (g.iff (h.signature hs))⟩

theorem shift (h : Same I J) (a : ℤ) : Same (Aq.shift a I) (Aq.shift a J) := by
  refine ⟨by simp [h.top],by simp [h.bot],?_⟩
  intro p q G X hs
  have ht := hs.shift (-a)
  rw [shift_twice,neg_add_cancel,shift_zero] at ht
  obtain ⟨Y,_,hy⟩ := det_twist G X (-a)
  have he := hy hs
  have hf := hy ((h.signature ht).shift a)
  rw [shift_twice,neg_add_cancel,shift_zero] at he hf
  exact he.trans ((h.iff ht).trans hf.symm)

end Same

theorem Induces.iff_of_isos (hs : Signature I p q) (ht : Signature J p q)
    (h : ∀ {V Z : Representations.{0} G.pair}, Induces G I V → Induces G J Z → Nonempty (V ≅ Z)) :
    Induces G I X ↔ Induces G J X := by
  obtain ⟨V,hv⟩ := induction_exists G hs
  obtain ⟨Z,hz⟩ := induction_exists G ht
  exact ⟨fun hx ↦ hz.transport (h hx hz).some, fun hx ↦ hv.transport (h hv hx).some.symm⟩

namespace Two

theorem identify (a b : ℤ) (ht : c.r+d.r = e.r+f.r) (hb : c.s+d.s = e.s+f.s)
    (ha : Admissible [c,d]) (ha' : Admissible [e,f])
    (hf : Fits c d a b) (hf' : Fits e f a b)
    (he : entries [c,d] = entries [e,f]) : Same [c,d] [e,f] := by
  refine ⟨by simpa [upper] using ht,by simpa [lower] using hb,?_⟩
  intro p q G X hs
  obtain ⟨hp,hq⟩ := signature.mp hs
  have hs' : Signature [e,f] p q := signature.mpr ⟨ht.symm.trans hp,hb.symm.trans hq⟩
  have hn : 0 < p+q := by have := c.pos; omega
  refine Induces.iff_of_isos hs hs' ?_
  intro V Z hv hz
  obtain ⟨h₁,h₂⟩ := invariant (two_rectangles hs ha hv) hq hf
  obtain ⟨h₃,h₄⟩ := invariant (two_rectangles hs' ha' hz) (hb.symm.trans hq) hf'
  have hl := hv.spectrum
  have hm := hz.spectrum
  obtain ⟨hc,hi⟩ := External.mediocre hs ha hv (HC_nonzero h₁)
  obtain ⟨hd,hj⟩ := External.mediocre hs' ha' hz (HC_nonzero h₃)
  rw [he] at hl
  exact two_values hn hc hi hl h₁ h₂ hd hj hm h₃ h₄

end Two

/-! ## Union and intersection of two crossing strings -/

namespace Column

def Contains (c d : Column) : Prop := c.low ≤ d.low ∧ d.high ≤ c.high
def band (c : Column) : Band := ⟨c.low,c.high,c.le_high⟩

@[simp] theorem turn_band (c : Column) : c.turn.band = c.band := by simp [band]
@[simp] theorem shift_r (c : Column) (a : ℤ) : (c.shift a).r = c.r := rfl
@[simp] theorem shift_s (c : Column) (a : ℤ) : (c.shift a).s = c.s := rfl
@[simp] theorem shift_low (c : Column) (a : ℤ) : (c.shift a).low = c.low+a := rfl
@[simp] theorem shift_size (c : Column) (a : ℤ) : (c.shift a).size = c.size := rfl
@[simp] theorem shift_high (c : Column) (a : ℤ) : (c.shift a).high = c.high+a := by
  simp only [high,shift_low,shift_size]
  omega

theorem entries_eq (c : Column) : c.entries = string c.low c.size := rfl

end Column

/-- The intersection is nonempty in all applications below. -/
structure Fusion (c d e f : Column) : Prop where
  top : d.high < c.high
  bot : d.low < c.low
  overlap : d.high+1 = c.low + c.s + d.s
  left : e.low = d.low
  right : f.low = c.low
  up : e.r + c.s = c.r + d.r
  down : e.s = c.s
  first : f.r = c.s
  last : f.s = d.s

namespace Fusion

theorem ends (h : Fusion c d e f) : e.high = c.high ∧ f.high = d.high := by
  obtain ⟨_,_,ho,hl,hr,hu,hd,h₁,h₂⟩ := h
  simp only [Column.high,Column.size,Nat.cast_add] at *
  omega

theorem spectrum (h : Fusion c d e f) : entries [c,d] = entries [e,f] := by
  have hk := h.ends
  obtain ⟨_,_,ho,hl,hr,hu,hd,h₁,h₂⟩ := h
  let m := (c.low-d.low).toNat
  have hm : d.low + m = c.low := by unfold m; omega
  have he : e.size = m + c.size := by simp only [Column.high] at hk; omega
  have hf : d.size = m + f.size := by simp only [Column.high] at hk; omega
  simp only [entries_cons,entries_nil,add_zero,Column.entries_eq,hl,hr,he,hf,string_add,hm]
  ac_rfl

theorem normalized (h : Fusion c d e f) (hx : c.low = d.r) : Same [c,d] [e,f] := by
  have hk := h.ends
  have he := h.spectrum
  obtain ⟨ht,hb,ho,hl,hr,hu,hd,h₁,h₂⟩ := h
  simp only [Column.high,Column.size,Nat.cast_add] at ho ht hk
  apply Two.identify ((d.r:ℤ)-d.s) ((c.s:ℤ)-c.r) (by omega) (by omega)
    (Two.admissible.mpr (.inl hb.le)) (Two.admissible.mpr (.inr (by
      simp only [Column.high,Column.size,Nat.cast_add]; omega)))
    (Two.fits_base hx (by omega) (by omega)) _ he
  apply Two.fits_right <;> first | omega | (simp only [Two.U₁,Two.U₂,Two.V₁,Two.V₂]; omega)

theorem shift (h : Fusion c d e f) (a : ℤ) :
    Fusion (c.shift a) (d.shift a) (e.shift a) (f.shift a) := by
  obtain ⟨ht,hb,ho,hl,hr,hu,hd,h₁,h₂⟩ := h
  constructor <;> simp only [Column.shift_high,Column.shift_low,Column.shift_s,Column.shift_r] <;> omega

theorem same (h : Fusion c d e f) : Same [c,d] [e,f] := by
  let a := (d.r:ℤ)-c.low
  have h' : Same (Aq.shift a [c,d]) (Aq.shift a [e,f]) :=
    (h.shift a).normalized (by simp [a])
  simpa only [shift_twice,neg_add_cancel,shift_zero] using h'.shift (-a)

end Fusion
end

end Upq.Aq

end
