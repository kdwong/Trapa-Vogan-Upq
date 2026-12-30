import Upq.UnmatchedWeights

/-! # Rectangles and trapezoids with the excess in the upper row

The entries of γ are the doubled contents of all paired positions,
with repetitions. The strictly decreasing array δ lists the doubled
contents of the unpaired positions. Equal contents are in the same block. -/

noncomputable section
namespace Upq.Angular
variable {n p d : ℕ}

def decreasingOrder {α : Type} [LinearOrder α] (f : Fin n → α) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (Tuple.sort f)

theorem decreasing {α : Type} [LinearOrder α] (f : Fin n → α) :
    Antitone (f ∘ decreasingOrder f) := fun _ _ h ↦
  Tuple.monotone_sort f (Fin.rev_le_rev.mpr h)

structure UpperBlocks (p : ℕ) (γ : Weight n) (δ : Weight d) where
  index : Fin p ≃ (Fin n ⊕ Fin d)
  ordered : Antitone (Sum.elim γ δ ∘ index)
  paired : Antitone γ
  singles : StrictAnti δ
  singleParity : ∀ j, (δ j - (p : ℤ) - n - 1) % 2 = 0
  blockParity : ∀ i, (∃ j, δ j = γ i) ∨ (γ i - (p : ℤ) - n) % 2 = 0

namespace UpperBlocks
variable {γ : Weight n} {δ : Weight d}

def upper (B : UpperBlocks p γ δ) : Weight p := Sum.elim γ δ ∘ B.index

def top (B : UpperBlocks p γ δ) (i : Fin p) : ℝ :=
  ((B.upper i : ℝ) - imbalance δ (B.upper i)) / 2

def bottom (_B : UpperBlocks p γ δ) (i : Fin n) : ℝ :=
  ((γ i : ℝ) + imbalance δ (γ i)) / 2

def residual (_B : UpperBlocks p γ δ) (i : Fin d) : ℝ :=
  ((δ i : ℝ) - imbalance δ (δ i)) / 2

theorem exists_of_bound (hp : p = n + d) (ha : Antitone γ) (hb : ∀ i, |γ i| ≤ (d : ℤ)) :
    Nonempty (UpperBlocks p γ (staircase d)) := by
  let e : Fin p ≃ (Fin n ⊕ Fin d) := Fintype.equivOfCardEq (by simp [hp])
  refine ⟨(decreasingOrder (Sum.elim γ (staircase d) ∘ e)).trans e,
    decreasing (Sum.elim γ (staircase d) ∘ e),ha,staircase_strict d,?_,?_⟩
  · intro j
    unfold staircase
    omega
  · intro i
    rcases rectangle_or_trapezoid (hb i) with h|h
    · exact .inl h
    · right
      omega

theorem top_eq (B : UpperBlocks p γ (staircase d)) (hb : ∀ i, |γ i| ≤ (d : ℤ)) (i) :
    B.top i = 0 := by
  have h : |B.upper i| ≤ (d : ℤ) := by
    unfold upper
    rw [Function.comp_apply]
    cases B.index i with
    | inl j => exact hb j
    | inr j => exact staircase_bound j
  simp [top,imbalance_eq h]

theorem bottom_eq (B : UpperBlocks p γ (staircase d)) (hb : ∀ i, |γ i| ≤ (d : ℤ)) (i) :
    B.bottom i = (γ i : ℝ) := by
  rw [bottom,imbalance_eq (hb i)]
  ring

theorem residual_eq (B : UpperBlocks p γ (staircase d)) (i) : B.residual i = 0 := by
  simp [residual,imbalance_eq (staircase_bound i)]

end UpperBlocks
end Upq.Angular
