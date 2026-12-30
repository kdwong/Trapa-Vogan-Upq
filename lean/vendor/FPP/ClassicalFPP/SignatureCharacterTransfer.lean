import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

noncomputable section

namespace ClassicalFPP

/-- If induction carries the terms of a character expansion to linearly independent
characters, a nonzero expansion cannot vanish after induction. -/
theorem signature_component_ne_zero_of_independent {ι L K : Type*} [Fintype ι]
    (c : ι → ℤ) (χL : ι → L → ℤ) (χK : ι → K → ℤ)
    (hind : LinearIndependent ℤ χK) (hL : (∑ i, c i • χL i) ≠ 0) :
    (∑ i, c i • χK i) ≠ 0 := by
  intro hK
  have hc : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hind c hK
  exact hL (by simp [hc])

/-- A family of compact characters is independent if each has a multiplicity-one
lowest type excluded from all the other characters of greater or equal lowest degree. -/
theorem linearIndependent_characters_of_lowest_types {J K D : Type*}
    [Fintype J] [LinearOrder D] (χ : J → K → ℤ) (lowest : J → K) (degree : J → D)
    (hone : ∀ i, χ i (lowest i) = 1)
    (hzero : ∀ i j, i ≠ j → degree i ≤ degree j → χ j (lowest i) = 0) :
    LinearIndependent ℤ χ := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter fun j ↦ c j ≠ 0
  obtain ⟨q, hq, hmin⟩ := s.exists_min_image degree ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsum := congrFun hc (lowest q)
  simp only [Finset.sum_apply, Pi.zero_apply] at hsum
  change (∑ j, c j • χ j (lowest q)) = 0 at hsum
  simp only [Int.zsmul_eq_mul] at hsum
  have hu (j : J) (_ : j ∈ Finset.univ) (hjq : j ≠ q) : c j * χ j (lowest q) = 0 := by
    by_cases hj : c j = 0
    · simp [hj]
    · rw [hzero q j hjq.symm (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)), mul_zero]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _) hu, hone q, mul_one] at hsum
  exact (Finset.mem_filter.mp hq).2 hsum

end ClassicalFPP
