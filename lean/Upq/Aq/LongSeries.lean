import Upq.Aq.ExactSegment

/-! # Bounded long exact sequences of Harish-Chandra modules -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}
  {W X Y Z U V : Representations.{0} G.pair} {A B C : Virtual G}

variable {L M N : ℕ → Representations.{0} G.pair} {n : ℕ}

def Connecting (L : ℕ → Representations.{0} G.pair) (A C : ℕ → Virtual G) (n : ℕ) :=
  ∃ B D : ℕ → Virtual G, (∀ j, Series G (L j) (B j)) ∧
    (∀ j > n+1, Subsingleton (L j).V) ∧
    D 0 = 0 ∧ D (n+2) = 0 ∧ ∀ j, B j + C j = A j + D j + D (j+1)

/-- The correction in degree j+1 is the class of the cokernel in
degree j. Exactness identifies this with the image of the connecting map. -/
theorem longSeries (i : ∀ j, L j ⟶ M j) (f : ∀ j, M j ⟶ N j)
    (d : ∀ j, N j ⟶ L (j+1))
    (h₀ : Function.Injective (linearMap (i 0)))
    (h₁ : ∀ j, (linearMap (d j)).range = (linearMap (i (j+1))).ker)
    (h₂ : ∀ j, (linearMap (i j)).range = (linearMap (f j)).ker)
    (h₃ : ∀ j, (linearMap (f j)).range = (linearMap (d j)).ker)
    {A C : ℕ → Virtual G} (hA : ∀ j, Series G (M j) (A j))
    (hC : ∀ j, Series G (N j) (C j))
    (ha : ∀ j > n, Subsingleton (M j).V) (hc : ∀ j > n, Subsingleton (N j).V) :
    Connecting L A C n := by
  choose R hR hK using fun j ↦ (hA j).kernel_cokernel (hC j) (f j)
  let D : ℕ → Virtual G := fun j ↦ Nat.casesOn j 0 R
  let B := fun j ↦ D j + (A j - C j + R j)
  have hB (j) : Series G (L j) (B j) := by
    cases j with
    | zero =>
      change Series G _ (0 + _)
      rw [zero_add]
      exact Series.first h₀ (h₂ 0) (hK 0)
    | succ j => exact Series.segment (h₃ j) (h₁ j) (h₂ (j+1)) (hR j) (hK (j+1))
  have hz (j : ℕ) (hj : n < j) : R j = 0 := by
    have := hc j hj
    exact (hR j).trivial (cokernelProjection_surjective (f j)).subsingleton
  refine ⟨B,D,hB,?_,rfl,hz (n+1) (by omega),?_⟩
  · intro j hj
    apply (hB j).zero_iff.mp
    cases j with
    | zero => omega
    | succ j =>
      change R j + (A (j+1) - C (j+1) + R (j+1)) = 0
      rw [hz j (by omega),hz _ (by omega),(hA _).trivial (ha _ (by omega)),
        (hC _).trivial (hc _ (by omega))]
      simp
  intro j
  change D j + (A j - C j + R j) + C j = A j + D j + R j
  abel

end Upq.Aq.Pf
end
