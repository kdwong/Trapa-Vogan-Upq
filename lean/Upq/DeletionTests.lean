import Upq.EndpointCounts

/-! # The first compact tests on the shorter list in Section 18 -/

namespace Upq.Angular
open Multiset

namespace SignPredicates
variable (S : SignPredicates)

/-- Section 5.5. -/
def Faces : Prop :=
  ∀ {L R}, Cut L R → S.Tests (L+R) → S.Tests L ∧ S.Tests R

/-- The same extremal face, with the defining factor in the first part. -/
def AuxiliaryFace : Prop :=
  ∀ {L R a}, Cut L R → S.E (L+R) a → S.E L a

/-- Lemmas 7.1 and 7.2, including the absence of zeros off the lattice. -/
def Poles : Prop :=
  ∀ {D b t}, S.Tests D → AtMost b D → b+1 < 2*t →
    (S.RegularAbove D t ↔ Falling D t)

/-- Casimir bound (33) and propagation of regularity, for s > b+1-a. -/
def UpperBound : Prop :=
  ∀ {D b a t}, S.Tests D → AtMost b D → S.E D a → 2*a < b → b+1-a ≤ t →
    S.RegularAbove D t

/-- Lemma 11.2. A chain in the first angular block may be removed
before the sign of H on the remainder is known. -/
def RemovePortion : Prop :=
  ∀ {D b a g}, AtMost b D → S.Tests (portion b a g + D) →
    S.E (portion b a g + D) a → S.E D (a+g)

/-- Lemma 11.3. -/
def RestoreTests : Prop :=
  ∀ {L R b t}, Uniform b L → Below b R → L ≠ 0 → b+1 < 2*t →
    (∀ x ∈ L, x.u < t) → S.Tests R → S.RegularAbove R t → S.E (L+R) t → S.Tests (L+R)

variable {S : SignPredicates} {D R : Rows} {g : ℕ} {a b : ℤ}

theorem tests_after_removal (faces : S.Faces) (poles : S.Poles) (bound : S.UpperBound)
    (restore : S.RestoreTests) (hb : AtMost b D) (het : S.Tests D) (he : S.E D a)
    (ha : 2*a < b) (sel : Selection D a b g R) (hr : S.E R (a+g)) : S.Tests R := by
  obtain ⟨L,K,hk,hl,ht⟩ := first_block (atMost_add.mp (sel.decomp ▸ hb)).2
  have hh : D = (portion b a g + L) + K := by rw [sel.decomp,hk,add_assoc]
  have hu : Uniform b (portion b a g + L) := by
    intro x hx
    rcases mem_add.mp hx with hx|hx
    · exact portion_uniform b _ _ x hx
    · exact hl x hx
  have hc := hu.cut ht
  have hK := (faces hc (hh ▸ het)).2
  by_cases hz : L = 0
  · simpa [hk,hz] using hK
  have hx : ∀ x ∈ portion b a g + L, x.u < a+g := by
    intro x hm
    exact sel.upper x (by rw [hh]; exact mem_add.mpr (.inl hm)) (hu x hm)
  have first : b+1 < 2*(a+g) := by have := sel.length; omega
  have inv := bound het hb he ha (t := a+g) (by have := sel.length; omega)
  have hf := (poles het hb first).mp inv
  rw [hh] at hf
  have hi := (poles hK (b := b) (fun x h ↦ (ht x h).le) first).mpr (hf.tail hc hx)
  rw [hk] at hr ⊢
  exact restore hl ht hz first (fun x h ↦ hx x (mem_add.mpr (.inr h))) hK hi hr

end SignPredicates
end Upq.Angular
