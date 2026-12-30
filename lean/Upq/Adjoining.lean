import Upq.DeletionTests
import Upq.Chain

/-! # The argument by minimality in Lemma 13.1 -/

namespace Upq.Angular
open Multiset

variable {x y : Row} {D L R : Rows}

theorem Strict.mono (h : Strict x D) (hr : R ≤ D) : Strict x R :=
  ⟨fun _ hx ↦ h.1 _ (mem_of_le hr hx),fun _ hx ↦ h.2 _ (mem_of_le hr hx)⟩

theorem Strict.extreme (h : Strict x D) : Extreme x D :=
  ⟨fun _ hy ↦ (h.2 _ hy).le,fun _ hy _ ↦ (h.1 _ hy).le⟩

theorem Strict.atMost (h : Strict x D) : AtMost x.γ D :=
  fun _ hy ↦ (h.1 _ hy).le

theorem Strict.dual_lt (h : Strict y.dual (dual D)) (hx : x ∈ D) : y.γ < x.γ := by
  simpa using h.1 _ (dual_mem.mpr hx)

theorem strict_exists (D : Rows) (v : ℤ) : ∃ x : Row, x.v = v ∧ Strict x D := by
  by_cases h : D = 0
  · exact ⟨⟨v,v,le_rfl⟩,rfl,by simp [Strict,Below,h]⟩
  obtain ⟨x,_,hu⟩ := exists_max_image Row.u h
  obtain ⟨y,_,hb⟩ := first_row h
  let u := max v (max (x.u+1) (y.γ+1-v))
  refine ⟨⟨u,v,le_max_left _ _⟩,rfl,?_,?_⟩
  · intro z hz
    change z.γ < u + v
    unfold u
    have := hb z hz
    omega
  · intro z hz
    change z.u < u
    unfold u
    have := hu z hz
    omega

namespace SignPredicates
variable (S : SignPredicates)

/-- The implication of Lemma 9.1 for deletion. -/
def DeleteExtreme : Prop :=
  ∀ {x D}, Extreme x D → S.Positive (x ::ₘ D) → S.Positive D

/-- The first assertion of Proposition 9.2, including the empty list. -/
def Insert : Prop :=
  ∀ {x D}, Extreme x D → S.Positive D → (S.Positive (x ::ₘ D) ↔ S.P D (x.v+1))

/-- The degree-one assertion of Proposition 9.2 and the unchanged face
of the positive remainder. -/
def FirstInsert : Prop :=
  ∀ {x D}, Extreme x D → AtMost x.γ D → S.Positive D →
    (S.Tests (x ::ₘ D) ↔ S.E D (x.v+1))

def DualPositive : Prop := ∀ D, S.Positive (dual D) ↔ S.Positive D

def DualTests : Prop := ∀ D, S.Tests (dual D) ↔ S.Tests D

def PositiveTests : Prop := ∀ {D}, S.Positive D → S.Tests D

def RestrictP : Prop := ∀ {D a}, S.P D a → S.E D a

def Vacuous : Prop := S.Positive 0 ∧ ∀ a, S.P 0 a

variable {S : SignPredicates} {m : ℕ} {a : ℤ}

/-- Lemma 13.1. -/
theorem Smaller.full (small : S.Smaller m) (ins : S.Insert) (first : S.FirstInsert)
    (h : D.card+2 ≤ m) (hp : S.Positive D) (he : S.E D a) : S.P D a := by
  obtain ⟨x,hx,hs⟩ := strict_exists D (a-1)
  have hv : x.v+1 = a := by omega
  rw [← hv] at he ⊢
  have ht := (first hs.extreme hs.atMost hp).mpr he
  exact (ins hs.extreme hp).mp (small _ (by rw [card_cons]; omega) ht)

theorem lower_extreme (dualP : S.DualPositive) (del : S.DeleteExtreme) (ins : S.Insert)
    (hy : Extreme y.dual (dual D)) (hp : S.Positive (y ::ₘ D)) :
    S.Positive D ∧ S.Q D (1-y.u) := by
  have hd := (dualP _).mpr hp
  rw [dual_cons] at hd
  have hpos := del hy hd
  refine ⟨(dualP D).mp hpos,?_⟩
  rw [Q,show 1-y.u = y.dual.v+1 by simp [Row.dual]; omega]
  exact (ins hy hpos).mp hd

end SignPredicates
end Upq.Angular
