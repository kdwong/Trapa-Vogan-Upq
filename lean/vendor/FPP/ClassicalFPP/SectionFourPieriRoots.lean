import ClassicalFPP.SectionFourSymplecticRadical
import ClassicalFPP.SectionFourUnfolding
import Mathlib.Algebra.Module.LinearMap.End

/-! The root-operator conditions for the two distinct-row symmetric-square
tensor occurrences in Lemma 4.2. These conditions are proved directly on
the actual symmetric-matrix representation. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem symmetricRoot_diagonal_zero (i j : I) (hij : i ≠ j) (b : I) :
    (symmetricRoot i j).val b b = 0 := by
  by_cases hi : i = b
  · subst b
    simp [symmetricRoot, Matrix.single, Ne.symm hij]
  · simp [symmetricRoot, Matrix.single, hi]

theorem symmetric_singleAction_zero (a b i j : I) (hi : b ≠ i) (hj : b ≠ j) :
    symmetricMatrixAction (Matrix.single a b 1) (symmetricRoot i j) = 0 := by
  apply Subtype.ext
  simp [symmetricMatrixAction_val, symmetricRoot, Matrix.transpose_single,
    Matrix.mul_add, Matrix.add_mul, Matrix.single_mul_single_of_ne,
    hi, hj, Ne.symm hi, Ne.symm hj]

theorem symmetric_singleAction_square_zero (a b i j : I) (hab : a ≠ b) (hij : i ≠ j) :
    (symmetricMatrixAction (Matrix.single a b 1) ^ 2) (symmetricRoot i j) = 0 := by
  let E : Matrix I I ℂ := Matrix.single a b 1
  let B := symmetricRoot i j
  have hE : E * E = 0 := by
    simp [E, Matrix.single_mul_single_of_ne, Ne.symm hab]
  have hEt : E.transpose * E.transpose = 0 := by
    rw [← Matrix.transpose_mul, hE, Matrix.transpose_zero]
  have hB : E * B.val * E.transpose = 0 := by
    simp only [E, Matrix.transpose_single, Matrix.single_mul_mul_single, B,
      symmetricRoot_diagonal_zero i j hij, mul_zero, zero_mul, Matrix.single_zero]
  apply Subtype.ext
  change E * (E * B.val + B.val * E.transpose) +
    (E * B.val + B.val * E.transpose) * E.transpose = 0
  calc
    _ = (E * E) * B.val + E * B.val * E.transpose +
        E * B.val * E.transpose + B.val * (E.transpose * E.transpose) := by noncomm_ring
    _ = 0 := by rw [hE, hEt, hB]; simp

theorem raisedPair_flat_wall_avoids_lower {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (raisedPair μ i j)) (a : Fin n)
    (heq : μ a.castSucc = μ a.succ) : a.succ ≠ i ∧ a.succ ≠ j := by
  have hab : a.castSucc < a.succ := Fin.castSucc_lt_succ
  have hd := hdom hab.le
  constructor
  · intro h
    have hai : a.castSucc ≠ i := by rw [← h]; exact hab.ne
    have haj : a.castSucc ≠ j := by
      have hlt : a.castSucc < j := hab.trans (h.symm ▸ hij)
      exact hlt.ne
    simp only [raisedPair, hai, haj, if_false, add_zero, h, if_true, hij.ne, heq] at hd
    omega
  · intro h
    by_cases hai : a.castSucc = i
    · have hlt : μ a.succ < μ a.castSucc := by simpa only [hai, h] using hstrip
      omega
    · have haj : a.castSucc ≠ j := by rw [← h]; exact hab.ne
      simp only [raisedPair, hai, haj, if_false, add_zero, h, if_true, hij.ne.symm, heq] at hd
      omega

theorem raisedPair_root_power_zero {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (raisedPair μ i j)) (a : Fin n) :
    (symmetricMatrixAction (Matrix.single a.castSucc a.succ 1) ^
      ((μ a.castSucc - μ a.succ).toNat + 1)) (symmetricRoot i j) = 0 := by
  have hab : a.castSucc < a.succ := Fin.castSucc_lt_succ
  have hm := hμ hab.le
  by_cases heq : μ a.castSucc = μ a.succ
  · have hs := raisedPair_flat_wall_avoids_lower μ i j hij hstrip hdom a heq
    simpa only [heq, sub_self, Int.toNat_zero, zero_add, pow_one] using
      symmetric_singleAction_zero a.castSucc a.succ i j hs.1 hs.2
  · have hgap : 1 ≤ (μ a.castSucc - μ a.succ).toNat := by omega
    exact Module.End.pow_map_zero_of_le (by omega)
      (symmetric_singleAction_square_zero a.castSucc a.succ i j hab.ne hij.ne)

theorem raisedPair_symmetric_weight {n : ℕ} (μ : Fin n → ℤ) (i j : Fin n) (a : Fin n → ℂ) :
    symmetricMatrixAction (Matrix.diagonal a) (symmetricRoot i j) =
      (∑ k, ((raisedPair μ i j k - μ k : ℤ) : ℂ) * a k) • symmetricRoot i j := by
  rw [symmetricRoot_weight]
  have hw (k : Fin n) : ((raisedPair μ i j k - μ k : ℤ) : ℂ) =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    simp only [raisedPair]
    split_ifs <;> push_cast <;> ring
  simp_rw [hw, add_mul, Finset.sum_add_distrib]
  simp

/-- The precise nonzero weight vector and all positive simple-root powers
required by the tensor-product multiplicity formula. No tensor-occurrence
theorem is assumed or asserted in this definition. -/
def SymmetricPieriConditions {n : ℕ} (μ τ : Fin (n + 1) → ℤ)
    (v : symmetricMatrices (Fin (n + 1))) : Prop :=
  v ≠ 0 ∧
    (∀ a : Fin (n + 1) → ℂ, symmetricMatrixAction (Matrix.diagonal a) v =
      (∑ k, ((τ k - μ k : ℤ) : ℂ) * a k) • v) ∧
    ∀ a : Fin n, (symmetricMatrixAction (Matrix.single a.castSucc a.succ 1) ^
      ((μ a.castSucc - μ a.succ).toNat + 1)) v = 0

theorem raisedPair_symmetric_pieri_conditions {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (raisedPair μ i j)) :
    SymmetricPieriConditions μ (raisedPair μ i j) (symmetricRoot i j) := by
  exact ⟨symmetricRoot_ne_zero i j, raisedPair_symmetric_weight μ i j,
    raisedPair_root_power_zero μ hμ i j hij hstrip hdom⟩

end ClassicalFPP.SectionFour
