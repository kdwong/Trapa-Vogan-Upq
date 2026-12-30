import ClassicalFPP.SectionThreeSpectral
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section

namespace ClassicalFPP.SectionThree

open scoped BigOperators

/-- A positive sum of signed coordinates contains a positive coordinate. -/
theorem exists_positive_coordinate_of_positive_sum {n : ℕ} (s : Fin n → ℝ)
    (hmean : 0 < ∑ i, s i) : ∃ i, 0 < s i := by
  by_contra h
  have hnonpos : ∀ i, s i ≤ 0 := fun i ↦ le_of_not_gt (fun hi ↦ h ⟨i, hi⟩)
  have := Finset.sum_nonpos (s := Finset.univ) (fun i _ ↦ hnonpos i)
  linarith

/-- The sum at two distinct positions of a decreasing list is bounded
below by the sum of its two smallest entries. -/
theorem two_smallest_sum_le {r : ℕ} (a : Fin (r + 2) → ℝ) (ha : Antitone a)
    (i j : Fin (r + 2)) (hij : i ≠ j) :
    a (Fin.last r).castSucc + a (Fin.last (r + 1)) ≤ a i + a j := by
  have hiLast := ha (Fin.le_last i)
  have hjLast := ha (Fin.le_last j)
  by_cases hi : i = Fin.last (r + 1)
  · have hj : j ≤ (Fin.last r).castSucc := by
      have hji : j ≠ Fin.last (r + 1) := fun h ↦ hij (hi.trans h.symm)
      have hjlt := j.isLt
      have hjval : (j : ℕ) ≠ r + 1 := fun h ↦ hji (Fin.ext h)
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
      omega
    have := ha hj
    rw [hi]
    linarith
  · have hi' : i ≤ (Fin.last r).castSucc := by
      have hilt := i.isLt
      have hival : (i : ℕ) ≠ r + 1 := fun h ↦ hi (Fin.ext h)
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_last]
      omega
    have := ha hi'
    linarith

/-- The type B terminal violation excludes a change of sign separately
on every fundamental chain. No bound on gaps between different chains is imposed. -/
theorem terminal_chains_positive_typeB
    {I : Type*} {r : ℕ} (a : Fin (r + 1) → ℝ) (ha : Antitone a)
    (hterminal : 1 < 2 * a (Fin.last r))
    (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 1))
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    ∀ i j, 0 < s i j := by
  intro i
  have hbound (j : Fin (size i + 1)) : a (Fin.last r) ≤ |s i j| := by
    rw [habs]
    exact ha (Fin.le_last _)
  apply terminal_chain_positive (s i)
  · intro j hz
    have := hbound j
    simp only [hz, abs_zero] at this
    linarith
  · intro j k _
    have := hbound j
    have := hbound k
    linarith
  · exact hstep i
  · exact exists_positive_coordinate_of_positive_sum (s i) (hmean i)

/-- The type D terminal violation uses the two smallest global absolute
coordinates. Distinct coordinates in a chain have distinct global positions. -/
theorem terminal_chains_positive_typeD
    {I : Type*} {r : ℕ} (a : Fin (r + 2) → ℝ) (ha : Antitone a)
    (hnonzero : ∀ k, 0 < a k)
    (hterminal : 1 < a (Fin.last r).castSucc + a (Fin.last (r + 1)))
    (size : I → ℕ) (s : ∀ i, Fin (size i + 1) → ℝ)
    (coordinate : ∀ i, Fin (size i + 1) → Fin (r + 2))
    (hcoordinate : ∀ i, Function.Injective (coordinate i))
    (habs : ∀ i j, |s i j| = a (coordinate i j))
    (hmean : ∀ i, 0 < ∑ j, s i j)
    (hstep : ∀ i (j : Fin (size i)), |s i j.succ - s i j.castSucc| ≤ 1) :
    ∀ i j, 0 < s i j := by
  intro i
  apply terminal_chain_positive (s i)
  · intro j hz
    have := hnonzero (coordinate i j)
    rw [← habs, hz, abs_zero] at this
    exact lt_irrefl _ this
  · intro j k hjk
    rw [habs, habs]
    exact hterminal.trans_le (two_smallest_sum_le a ha _ _
      (fun h ↦ hjk (hcoordinate i h)))
  · exact hstep i
  · exact exists_positive_coordinate_of_positive_sum (s i) (hmean i)

end ClassicalFPP.SectionThree
