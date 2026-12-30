import Upq.Radii
import Upq.AfterDeletion

/-! # Section 18, the first angular block -/

namespace Upq.Angular
open Multiset

variable {D R L : Rows} {b a : ℤ} {g : ℕ}

theorem TailCounts.stopped (h : TailCounts D b a)
    (hd : D = portion b a g + R) (hg : b-2*a+2 ≤ (g : ℤ))
    (hn : slot b (a+g) ∉ R) : Selection D a b g R := by
  refine ⟨hd,hg,?_⟩
  intro x hx hγ
  by_contra! hle
  have hc := h.mono (u := a+g) (by omega) hle
  rw [slot_of_γ hγ] at hc
  have hm : x ∈ D := by rw [hd]; exact mem_add.mpr (.inr hx)
  have hit := count_pos.mp ((count_pos.mpr hm).trans_le hc)
  rw [hd,mem_add] at hit
  have hu := portion_upper b a g _ (hit.resolve_right hn)
  rw [slot_upper (by omega)] at hu
  omega

theorem capacity_add_tail (h : Below b R) (L : Rows) (u : ℤ) :
    capacity (L+R) b u = capacity L b u := by
  have hn : slot b u ∉ R := fun hm ↦ (h _ hm).ne (slot_γ b u)
  simp [capacity,count_add,count_eq_zero_of_notMem hn]

namespace SignPredicates
variable (S : SignPredicates)

/-- The necessary multiplicity inequalities in Lemma 9.4. -/
def EqualCounts : Prop := ∀ {L b}, Uniform b L → S.Tests L → PairedCounts L b

/-- Equation (77). -/
def LowerCounts : Prop :=
  ∀ {D b a}, AtMost b D → S.Tests D → S.E D a → 2*a < b → TailCounts D b a

variable {S : SignPredicates} {y : Row} {m : ℕ}

theorem first_counts (faces : S.Faces) (equal : S.EqualCounts)
    (hb : AtMost b D) (ht : S.Tests D) : PairedCounts D b := by
  obtain ⟨L,R,rfl,hl,hr⟩ := first_block hb
  intro u hu
  rw [capacity_add_tail hr,capacity_add_tail hr]
  exact equal hl (faces (hl.cut hr) ht).1 u hu

theorem select_portion (faces : S.Faces) (af : S.AuxiliaryFace)
    (equal : S.EqualCounts) (lower : S.LowerCounts) (h : S.Obstruction m D y a b) :
    ∃ g R, Selection D a b g R := by
  have hc : Cut D {y} := by
    intro x hx z hz
    rw [mem_singleton.mp hz]
    exact h.last.dual_lt hx
  have ht := (faces hc (by rw [add_comm,singleton_add]; exact h.tests)).1
  have he := af hc (a := a) (by rw [add_comm,singleton_add]; exact h.auxiliary)
  have hp := first_counts faces equal h.first ht
  have hl := lower h.first ht he h.gap
  obtain ⟨g,hg,R,hr,hs⟩ := maximal_portion (available hl hp h.gap h.radius)
  exact ⟨g,R,hl.stopped hr (by omega) hs⟩

end SignPredicates
end Upq.Angular
