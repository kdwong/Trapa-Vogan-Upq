import Upq.MoveEnds

/-! # From the two extreme rows to a mixed form

We obtain h > 0 before using the block matrix in Section 14. This
avoids the analysis of the zero value of h by a limiting argument. -/

namespace Upq.Angular.SignPredicates
open Multiset

variable (S : SignPredicates)

/-- The implication from (84), (85), (87) and (88) for h > 0.
The last row must come first in radial order. -/
def LastRow : Prop :=
  ∀ {D : Rows} {y : Row} {a : ℤ}, Strict y.dual (dual D) →
    (∀ w ∈ D, w.diameter < y.diameter) → y.v < a → 0 < (D.card : ℤ)+a-y.u →
    S.Positive D → S.Positive (y ::ₘ D) → S.P D a → S.Q D (1-y.u) →
    S.Mixed D a y.u 1 → S.P (y ::ₘ D) a

variable {S : SignPredicates} {m : ℕ} {x y z : Row} {D : Rows}

theorem Distant.left_sign (h : S.Distant m x y D) (faces : S.Faces)
    (small : S.Smaller m) (ins : S.Insert) (hp : S.Positive D) : S.P D (x.v+1) := by
  have hc : Cut (x ::ₘ D) {y} := by
    intro w hw t ht
    rw [mem_singleton.mp ht]
    rcases mem_cons.mp hw with rfl|hw
    · exact h.upper.1 _ (mem_cons_self _ _)
    · exact h.lower.dual_lt hw
  have ht := (faces hc (by rw [add_comm,singleton_add,cons_swap]; exact h.fails.1)).1
  have hs : (x ::ₘ D).card < m := by rw [card_cons,← h.size]; omega
  exact (ins (h.upper.mono (le_cons_self _ _)).extreme hp).mp (small _ hs ht)

theorem Distant.mixed (h : S.Distant m x y D) (hz : z ∈ D) (orientation : x.v+y.u ≤ z.γ)
    (small : S.Smaller m) (top : S.RemoveCounter m) (large : S.LargeRadius m)
    (dualP : S.DualPositive) (del : S.DeleteExtreme) (ins : S.Insert)
    (tests : S.PositiveTests) (faces : S.Faces) (af : S.AuxiliaryFace)
    (equal : S.EqualCounts) (lower : S.LowerCounts) (last : S.LastRow) :
    ∃ b, S.Obstruction m D y (x.v+1) b := by
  obtain ⟨_,hy,he,hn⟩ := top (by simpa using h.size) h.fails h.upper.extreme
  obtain ⟨hp,hq⟩ := lower_extreme dualP del ins h.lower.extreme hy
  have hl := h.left_sign faces small ins hp
  obtain ⟨u,hu,hb⟩ := first_row h.middle
  have hlt := h.lower.dual_lt hu
  have hb' := atMost_cons.mpr ⟨hlt.le,hb⟩
  obtain ⟨hg,v,hv,hvγ,hvu⟩ := large (by simpa using h.size) hy he hn (mem_cons_of_mem hu) hb'
  have hv' : v ∈ D := (mem_cons.mp hv).resolve_left (fun e ↦ hlt.ne (e ▸ hvγ))
  have hr : ∃ v ∈ D, v.γ = u.γ ∧ u.γ-(x.v+1) < v.u := ⟨v,hv',hvγ,hvu⟩
  have ho : x.v+1+y.u-1 ≤ u.γ := by have := hb z hz; omega
  refine ⟨u.γ,h.size.symm,h.lower,hb,hr,hg,ho,hp,hl,hq,tests hy,he,?_⟩
  have hc : Cut D {y} := fun w hw t ht ↦ (mem_singleton.mp ht).symm ▸ h.lower.dual_lt hw
  have ha := af hc (a := x.v+1) (by rw [add_comm,singleton_add]; exact he)
  have hcard := enough_rows faces equal lower (tests hp) ha hb hg hr
  have hpos : 0 < (D.card : ℤ)+(x.v+1)-y.u := by omega
  exact fun hm ↦ hn (last h.lower h.radial h.left hpos hp hy hl hq hm)

end Upq.Angular.SignPredicates
