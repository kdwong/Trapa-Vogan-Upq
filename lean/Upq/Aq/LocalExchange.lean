import Upq.Aq.Fusion
import Upq.Aq.SelectExterior

/-! # Exterior translation of a contained interval in either position -/

noncomputable section
section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open scoped Classical
variable {p q n : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J : Columns} {c d : Column} {k δ : ℤ} {α β γ : Type}


theorem Family.equal (M : Family G) (hs : Signature I p q)
    (ha : Admissible I) (ha' : Admissible J) (he : Same I J) :
    initial M.V I = initial M.V J := by
  obtain ⟨Z,hz⟩ := induction_exists G hs
  have h := (he.iff hs).mp hz
  rcases M.value hs ha hz with ⟨x,hx⟩|⟨a,b,hx⟩
  · exact hx.trans (M.zero (he.signature hs) ha' h x).symm
  exact hx.trans (M.simple (he.signature hs) ha' h a b).symm

theorem Family.compare (M : Family G) (hs : Signature I p q) (hs' : Signature J p q)
    (ha : Admissible I) (ha' : Admissible J) (he : initial M.V I = initial M.V J) :
    Induces G I X ↔ Induces G J X :=
  Induces.iff_of_isos hs hs' fun h₁ h₂ ↦ M.iso hs hs' ha ha' h₁ h₂ he

namespace ExteriorStep

def two (a b : ℤ) (x : α → ℤ) (y : β → ℤ) : α ⊕ β → Cell :=
  Sum.elim (fun i ↦ (a,x i)) (fun j ↦ (b,y j))

variable [Fintype α] [Fintype β] {x : α → ℤ} {y : β → ℤ}

theorem pair_enum (a b : ℤ) (hx : enum x = c.entries) (hy : enum y = d.entries) :
    enum (two a b x y) = stripe a c + stripe b d := by
  rw [enum_sum,stripe,stripe,← hx,← hy,enum_map,enum_map]
  rfl

theorem move_enum (a b δ : ℤ) (hx : enum x = c.entries) (hy : enum y = d.entries) :
    enum (move δ (two a b x y) lastPart) = stripe a c + stripe b (d.shift δ) := by
  have he : move δ (two a b x y) lastPart = two a b x (fun i ↦ y i + δ) := by
    funext i
    cases i <;> simp [move,lastPart,two]
  rw [he]
  apply pair_enum _ _ hx
  change enum ((fun z ↦ z + δ) ∘ y) = _
  rw [← enum_map,hy]
  simp only [Column.entries,Multiset.map_map,Column.shift,Function.comp_def,Column.size]
  congr 1
  funext i
  ring

theorem covered (hx : enum x = c.entries) (h : c.Contains d) :
    ∀ z ∈ c.entries + d.entries, ∃ j, x j = z := by
  intro z hz
  rw [← mem_enum,hx]
  rcases Multiset.mem_add.mp hz with hm|hm
  · exact hm
  obtain ⟨hl,hr⟩ := Column.mem_entries.mp hm
  exact Column.mem_entries.mpr ⟨h.1.trans hl,hr.trans h.2⟩

variable (M : Family G) (hδ : δ = 1 ∨ δ = -1) (h : c.Contains (d.shift δ))
include hδ h

theorem second (hs : Signature [c,d] p q) :
    M.project δ d.size (entries [c,d.shift δ]) (initial M.V [c,d]) =
      initial M.V [c,d.shift δ] := by
  obtain ⟨x,hx⟩ := enumerate (α := Fin c.size) c.entries (by simp)
  obtain ⟨y,hy⟩ := enumerate (α := Fin d.size) d.entries (by simp)
  have hv : enum (two 0 1 x y) = cells 0 [c,d] := by simp [pair_enum _ _ hx hy]
  rw [← Fintype.card_fin d.size]
  refine project M hs hδ (two 0 1 x y) hv (k := 0) (fun _ ↦ rfl)
    (by simp) (by simp) ?_ ?_
  · simp [move_enum _ _ _ hx hy]
  simpa only [entries_cons,entries_nil,add_zero,two,Sum.elim_inl] using covered hx h

theorem first (hs : Signature [d,c] p q) :
    M.project δ d.size (entries [d.shift δ,c]) (initial M.V [d,c]) =
      initial M.V [d.shift δ,c] := by
  obtain ⟨x,hx⟩ := enumerate (α := Fin c.size) c.entries (by simp)
  obtain ⟨y,hy⟩ := enumerate (α := Fin d.size) d.entries (by simp)
  have hv : enum (two 1 0 x y) = cells 0 [d,c] := by simp [pair_enum _ _ hx hy,add_comm]
  rw [← Fintype.card_fin d.size]
  refine project M hs hδ (two 1 0 x y) hv (k := 1) (fun _ ↦ rfl)
    (by simp) (by simp) ?_ ?_
  · simp [move_enum _ _ _ hx hy,add_comm]
  simpa only [entries_cons,entries_nil,add_zero,zero_add,two,Sum.elim_inl,add_comm] using covered hx h

end ExteriorStep
end Upq.Aq.Pf
end

section
open ClassicalFPP CategoryTheory
namespace Upq.Aq
open Angular
variable {p q : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {D S : Rows} {a b r : ℤ} {L : Multiset ℤ} {A : Order q}
variable {I J K : Columns} {c d e f : Column}

/-! ## Interchanging two columns in the containment range -/

/-- In [c,d] the large string c moves to the right, becoming f.
The small string retains its entries and interchanges its two ranks. -/
structure Exchange (c d f : Column) : Prop where
  inside : c.Contains d
  left : d.s ≤ c.r
  right : d.r ≤ c.s
  low : f.low = c.low
  first : f.r + d.s = c.r + d.r
  second : f.s + d.r = c.s + d.s

namespace Exchange

theorem size (h : Exchange c d f) : f.size = c.size := by
  have := h.first
  have := h.second
  unfold Column.size
  omega

theorem high (h : Exchange c d f) : f.high = c.high := by rw [Column.high,h.low,h.size]; rfl

theorem band (h : Exchange c d f) : f.band = c.band := by simp [Column.band,h.low,h.high]

theorem reverse (h : Exchange c d f) : Exchange f d.turn c := by
  have := h.left
  have := h.right
  have := h.first
  have := h.second
  refine ⟨by simpa [Column.Contains,h.low,h.high] using h.inside,?_,?_,h.low.symm,?_,?_⟩ <;>
    simp only [Column.turn_r,Column.turn_s] <;> omega

theorem change (h : Exchange c d f) (e : Column)
    (hr : e.r = d.r) (hs : e.s = d.s) (he : c.Contains e) : Exchange c e f :=
  ⟨he,hs.le.trans h.left,hr.le.trans h.right,h.low,by rw [hr,hs,h.first],by rw [hr,hs,h.second]⟩

theorem spectrum (h : Exchange c d f) : entries [c,d] = entries [d.turn,f] := by
  simp only [entries_cons,entries_nil,add_zero,Column.entries_eq,h.low,h.size,Column.turn_low,
    Column.turn_size]
  exact add_comm _ _

theorem base (h : Exchange c d f) (hl : c.low = d.r) (hr : d.low = c.s)
    (hn : c.s+d.s ≤ c.r+d.r) : Same [c,d] [d.turn,f] := by
  have he := h.first
  have hs := h.second
  have ha := h.left
  have hb := h.right
  have hc := h.low
  refine Two.identify ((d.r:ℤ)-d.s) ((c.s:ℤ)-c.r) (by simp; omega) (by simp; omega)
    (Two.admissible.mpr (.inr h.inside.2)) (Two.admissible.mpr (.inl h.reverse.inside.1))
    (Two.fits_base hl hr (by omega)) ?_ h.spectrum
  apply Two.fits_left <;> simp [Two.U₁,Two.U₂,Two.V₁,Two.V₂] <;> omega

theorem step (h : Exchange c d f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (he : c.Contains (d.shift ε)) (hs : Same [c,d] [d.turn,f]) :
    Same [c,d.shift ε] [(d.shift ε).turn,f] := by
  have hp := hs.top
  have hq := hs.bot
  simp only [upper,lower,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hp hq
  refine ⟨by simpa [upper] using hp,by simpa [lower] using hq,?_⟩
  intro p q G X ha
  have ha' : Signature [c,d] p q := by simpa [Two.signature] using ha
  let M := Pf.External.leviCharacters G
  have hb := hs.signature ha'
  have hh : f.Contains (d.turn.shift ε) := by simpa [Column.Contains,h.low,h.high] using he
  have hb' : Signature [d.turn.shift ε,f] p q := by simpa [Two.signature] using hb
  have h₀ := M.equal ha' (Two.admissible.mpr (.inr h.inside.2))
    (Two.admissible.mpr (.inl h.reverse.inside.1)) hs
  have h₁ := Pf.ExteriorStep.second M hε he ha'
  have h₂ := Pf.ExteriorStep.first M hε hh hb
  have ee : entries [d.turn.shift ε,f] = entries [c,d.shift ε] := by
    simp only [entries_cons,entries_nil,add_zero,Column.entries_eq,Column.shift_low,
      Column.shift_size,Column.turn_low,Column.turn_size,h.low,h.size]
    exact add_comm _ _
  rw [ee,Column.turn_size,← h₀] at h₂
  exact M.compare ha hb' (Two.admissible.mpr (.inr he.2))
    (Two.admissible.mpr (.inl hh.1)) (h₁.symm.trans h₂)

end Exchange

/-! ## The two compact factors and translation through the entire interval -/

theorem Same.turn (h : Same I J) : Same (Aq.turn I) (Aq.turn J) := by
  refine ⟨by simp [h.bot],by simp [h.top],?_⟩
  intro p q G X hs
  have h₁ := ChangeSign.interchange (J := Aq.turn I) G X
  have h₂ := ChangeSign.interchange (J := Aq.turn J) G X
  have hs' : Signature I q p := by simpa [Signature,and_comm] using hs
  rw [turn_turn] at h₁ h₂
  exact h₁.trans ((h.iff (G := ChangeSign.reverse G) (X := X) hs').trans h₂.symm)

theorem Column.shift_shift (c : Column) (a b : ℤ) :
    (c.shift a).shift b = c.shift (a+b) := by simp [Column.shift,add_assoc]
@[simp] theorem Column.shift_zero (c : Column) : c.shift 0 = c := by simp [Column.shift]

namespace Exchange

theorem turn (h : Exchange c d f) : Exchange c.turn d.turn f.turn :=
  ⟨by simpa [Column.Contains] using h.inside,h.right,h.left,h.low,h.second,h.first⟩

theorem shift (h : Exchange c d f) (a : ℤ) : Exchange (c.shift a) (d.shift a) (f.shift a) :=
  ⟨by simpa [Column.Contains] using h.inside,h.left,h.right,by simp [h.low],h.first,h.second⟩

theorem normalized {d : Column} (h : Exchange c d f) (hl : c.low = d.r)
    (hn : c.s+d.s ≤ c.r+d.r) : Same [c,d] [d.turn,f] := by
  by_cases e : d.low = c.s
  · exact h.base hl e hn
  let ε : ℤ := if d.low < c.s then -1 else 1
  have hε : ε = 1 ∨ ε = -1 := by unfold ε; split <;> simp
  have hu := h.left
  have hv := h.right
  obtain ⟨h₁,h₂⟩ := h.inside
  have hk : c.Contains (d.shift (-ε)) := by
    simp only [Column.Contains,Column.shift_low,Column.shift_high]
    simp only [Column.high,Column.size,Nat.cast_add] at h₂ ⊢
    unfold ε
    split <;> omega
  have hg := h.change (d.shift (-ε)) rfl rfl hk
  have hi := normalized hg hl hn
  have he : (d.shift (-ε)).shift ε = d := by rw [Column.shift_shift,neg_add_cancel,Column.shift_zero]
  simpa only [he] using hg.step hε (by rw [he]; exact h.inside) hi
termination_by (d.low - (c.s:ℤ)).natAbs
decreasing_by
  rw [Column.shift_low]
  split <;> omega

theorem upper (h : Exchange c d f) (hn : c.s+d.s ≤ c.r+d.r) :
    Same [c,d] [d.turn,f] := by
  let a := (d.r:ℤ)-c.low
  have he : Same (Aq.shift a [c,d]) (Aq.shift a [d.turn,f]) :=
    (h.shift a).normalized (by simp [a]) hn
  simpa only [shift_twice,neg_add_cancel,shift_zero] using he.shift (-a)

theorem same (h : Exchange c d f) : Same [c,d] [d.turn,f] := by
  rcases le_total (c.s+d.s) (c.r+d.r) with hn|hn
  · exact h.upper hn
  exact (h.turn.upper hn).turn

end Exchange

end Upq.Aq
end

end
