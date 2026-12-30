import Upq.LeadingDeletion

/-! # The first assertion of Proposition 13.3 -/

namespace Upq.Angular.SignPredicates
open Multiset
variable (S : SignPredicates)

/-- The upper version of Proposition 10.2. -/
def DeleteTests : Prop :=
  ∀ {x D}, Extreme x D → S.Tests (x ::ₘ D) → S.Tests D

def DeleteLeading (m : ℕ) : Prop :=
  ∀ {x D}, (x ::ₘ D).card < m → S.Positive (x ::ₘ D) → Leading x D → S.Positive D

variable {S : SignPredicates} {m : ℕ} {D L R : Rows} {x : Row} {a : ℤ}

/-- Each deleted row lies strictly above the given argument. -/
theorem restore_p (leading : S.DeleteLeading m) (outside : S.Outside)
    (hc : Cut L R) (ha : ∀ y ∈ L, a < y.v) (hsize : (L+R).card < m)
    (hp : S.Positive (L+R)) (hr : S.P R a) : S.P (L+R) a := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    by_cases hl : L = 0
    · simpa [hl] using hr
    obtain ⟨y,K,rfl,hy⟩ := leading_row hl
    have hb : Below y.γ R := hc y (mem_cons_self _ _)
    have hk : Leading y (K+R) := by
      refine ⟨atMost_add.mpr ⟨hy.1,fun _ hz ↦ (hb _ hz).le⟩,?_⟩
      intro z hz h
      exact hy.2 z ((mem_add.mp hz).resolve_right (fun h' ↦ (hb _ h').ne h)) h
    rw [cons_add] at hp hsize ⊢
    have hpos := leading hsize hp hk
    apply outside hpos hp (.inl (ha y (mem_cons_self _ _)).le)
    apply ih K (lt_cons_self _ _) _ _ _ hpos
    · exact fun z hz ↦ hc z (mem_cons_of_mem hz)
    · exact fun z hz ↦ ha z (mem_cons_of_mem hz)
    · rw [card_cons] at hsize
      omega

def RemoveCounter (S : SignPredicates) (m : ℕ) : Prop :=
  ∀ {x D}, (x ::ₘ D).card = m → S.Fails (x ::ₘ D) → Extreme x D →
    AtMost x.γ D ∧ S.Positive D ∧ S.E D (x.v+1) ∧ ¬ S.P D (x.v+1)

theorem remove_counter (del : S.DeleteTests) (ins : S.Insert) (first : S.FirstInsert)
    (faces : S.Faces) (outside : S.Outside) (leading : S.DeleteLeading m)
    (small : S.Smaller m) (size : (x ::ₘ D).card = m) (hf : S.Fails (x ::ₘ D))
    (hx : Extreme x D) :
    AtMost x.γ D ∧ S.Positive D ∧ S.E D (x.v+1) ∧ ¬ S.P D (x.v+1) := by
  rw [card_cons] at size
  have hd : D.card < m := by omega
  have ht := del hx hf.1
  have hp := small D hd ht
  have hn : ¬ S.P D (x.v+1) := fun h ↦ hf.2 ((ins hx hp).mpr h)
  suffices h : AtMost x.γ D from ⟨h,hp,(first hx h hp).mp hf.1,hn⟩
  obtain ⟨L,R,rfl,hl,hr⟩ := upper_part x D
  by_cases he : L = 0
  · simpa [he] using hr
  have hc := leading_before hl hr
  have hc' : Cut L R := fun y hy z hz ↦ hc y hy z (mem_cons_of_mem hz)
  have hcard : R.card+2 ≤ m := by
    rw [card_add] at size
    have := card_pos.mpr he
    omega
  have hpr := small R (by omega) (faces hc' ht).2
  have htr := (faces hc (by rw [add_cons]; exact hf.1)).2
  have her := (first (hx.mono (le_add_left _ _)) hr hpr).mp htr
  have hpoly := small.full ins first hcard hpr her
  have ha : ∀ y ∈ L, x.v+1 < y.v :=
    fun y hy ↦ hx.lower_bound (mem_add.mpr (.inl hy)) (hl y hy)
  exact False.elim (hn (restore_p leading outside hc' ha hd hp hpoly))

end Upq.Angular.SignPredicates
