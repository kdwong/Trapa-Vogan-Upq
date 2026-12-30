import Upq.CounterTop
import Upq.SelectPortion

/-! # The second assertion of Proposition 13.3 -/

namespace Upq.Angular.SignPredicates
open Multiset

variable {S : SignPredicates} {x : Row} {D : Rows} {m : ℕ} {a : ℤ}

theorem remove_lower (remove : S.RemovePortion) (h : AtMost x.γ D)
    (ht : S.Tests (x ::ₘ D)) (he : S.E (x ::ₘ D) x.v) : S.E D (x.v+1) := by
  have hp : portion x.γ x.v 1 + D = x ::ₘ D := by
    rw [portion,portion,cons_add,zero_add,← (slot_eq (t := x.v) (rfl : x.γ = x.γ)).mpr (.inr rfl)]
  simpa using remove (a := x.v) (g := 1) h (hp.symm ▸ ht) (hp.symm ▸ he)

def LargeRadius (S : SignPredicates) (m : ℕ) : Prop :=
  ∀ {D : Rows} {a : ℤ} {x : Row}, D.card+1 = m → S.Positive D → S.E D a → ¬ S.P D a →
    x ∈ D → AtMost x.γ D → 2*a < x.γ ∧ ∃ y ∈ D, y.γ = x.γ ∧ x.γ-a < y.u

theorem large_radius (small : S.Smaller m) (leading : S.DeleteLeading m)
    (tests : S.PositiveTests) (ins : S.Insert) (first : S.FirstInsert)
    (below : S.BelowPoint) (outside : S.Outside) (remove : S.RemovePortion)
    (lower : S.LowerPoint) (upper : S.UpperPoint) : S.LargeRadius m := by
  intro D a x size hp he hn hx hb
  have hgap : 2*a < x.γ := by
    by_contra! h
    exact hn (upper hp (fun _ hy ↦ (hb _ hy).trans h) he)
  refine ⟨hgap,?_⟩
  obtain ⟨y,R,rfl,hy⟩ := leading_row (card_pos.mp (card_pos_iff_exists_mem.mpr ⟨x,hx⟩))
  have hγ : y.γ = x.γ := le_antisymm (hb _ (mem_cons_self _ _))
    (atMost_cons.mpr ⟨le_refl _,hy.1⟩ _ hx)
  have hr := leading (by omega) hp hy
  rw [card_cons] at size
  have hl : y.v < a := by
    by_contra! h
    rcases h.eq_or_lt with rfl|hlt
    · have h₁ := remove_lower remove hy.1 (tests hp) he
      exact hn (lower hy.1 hr hp (small.full ins first (by omega) hr h₁))
    · have h₁ := below hy.1 (tests hp) (tests hr) hlt he
      exact hn (outside hr hp (.inl h) (small.full ins first (by omega) hr h₁))
  exact ⟨y,mem_cons_self _ _,hγ,by unfold Row.γ at hγ; unfold Row.γ; omega⟩

/-- The rightmost requested endpoint is present in a row whose lower
endpoint is at most a−1. In particular the list has at least three rows. -/
theorem enough_rows (faces : S.Faces) (equal : S.EqualCounts) (lower : S.LowerCounts)
    (ht : S.Tests D) (he : S.E D a) (hb : AtMost x.γ D)
    (hgap : 2*a < x.γ) (hr : ∃ y ∈ D, y.γ = x.γ ∧ x.γ-a < y.u) :
    x.γ - 2*a + 2 ≤ (D.card : ℤ) := by
  have hs := available (lower hb ht he hgap) (first_counts faces equal hb ht) hgap hr
  have hh := card_le_card hs
  rw [portion_card] at hh
  omega

end Upq.Angular.SignPredicates
