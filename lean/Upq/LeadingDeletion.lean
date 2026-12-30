import Upq.OrderRows

/-! # Deleting a row of largest radius in the first angular block -/

namespace Upq.Angular
open Multiset
variable {x y : Row} {D : Rows} {m : ℕ}

theorem Extreme.cons_lt (he : Extreme y D) (hu : x.u < y.u) : Extreme y (x ::ₘ D) := by
  constructor
  · intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact hu.le
    · exact he.1 _ hz
  · intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact fun h ↦ False.elim (hu.ne h)
    · exact he.2 _ hz

namespace SignPredicates
variable (S : SignPredicates)

/-- The strict inequality in Lemma 12.1. -/
def BelowPoint : Prop :=
  ∀ {x D z}, AtMost x.γ D → S.Tests (x ::ₘ D) → S.Tests D →
    z < x.v → S.E (x ::ₘ D) z → S.E D z

/-- Lemma 9.3. -/
def Outside : Prop :=
  ∀ {x D z}, S.Positive D → S.Positive (x ::ₘ D) → (z ≤ x.v ∨ x.u ≤ z) →
    S.P D z → S.P (x ::ₘ D) z

/-- Proposition 12.2. -/
def LowerPoint : Prop :=
  ∀ {x D}, AtMost x.γ D → S.Positive D → S.Positive (x ::ₘ D) →
    S.P D (x.v+1) → S.P (x ::ₘ D) x.v

/-- Corollary 7.3. -/
def UpperPoint : Prop :=
  ∀ {D a}, S.Positive D → AtMost (2*a) D → S.E D a → S.P D a

variable {S : SignPredicates}

/-- Lemma 13.2. -/
theorem Smaller.delete_leading (small : S.Smaller m)
    (del : S.DeleteExtreme) (ins : S.Insert) (first : S.FirstInsert)
    (tests : S.PositiveTests) (restrictP : S.RestrictP) (below : S.BelowPoint)
    (hsize : (x ::ₘ D).card < m) (hp : S.Positive (x ::ₘ D)) (hx : Leading x D) :
    S.Positive D := by
  induction D using Multiset.strongInductionOn with
  | _ D ih =>
    by_cases h : Extreme x D
    · exact del h hp
    have hd : D ≠ 0 := by
      rintro rfl
      exact h (by simp [Extreme])
    obtain ⟨y,R,rfl,hy⟩ := extreme_row hd
    have hu : x.u < y.u := by
      by_contra! hu
      apply h
      refine ⟨?_,fun z hz _ ↦ hx.1 z hz⟩
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact hu
      · exact (hy.1 _ hz).trans hu
    have hlt := hx.compare hu
    have hye := hy.cons_lt hu
    rw [cons_swap] at hp
    have hrest := del hye hp
    have hpoly := (ins hye hrest).mp hp
    have hsmall : (x ::ₘ R).card < m := by simp only [card_cons] at hsize ⊢; omega
    have hr := ih R (lt_cons_self _ _) hsmall hrest (hx.mono (le_cons_self _ _))
    have he := below (hx.mono (le_cons_self _ _)).1 (tests hrest) (tests hr) hlt (restrictP hpoly)
    apply (ins hy hr).mpr
    exact small.full ins first (by rw [card_cons] at hsmall; omega) hr he

end SignPredicates
end Upq.Angular
