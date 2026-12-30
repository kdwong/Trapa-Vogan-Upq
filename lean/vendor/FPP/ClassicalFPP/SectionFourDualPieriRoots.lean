import ClassicalFPP.SectionFourPieriRoots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The contragredient symmetric-square action and the root conditions
for removing two boxes in distinct rows. -/

noncomputable section
open scoped BigOperators

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

def negativeTransposeLieHom : Matrix I I ℂ →ₗ⁅ℂ⁆ Matrix I I ℂ where
  toFun A := -A.transpose
  map_add' A B := by simp; abel
  map_smul' c A := by simp
  map_lie' {A B} := by
    change -(A * B - B * A).transpose = (-A.transpose) * (-B.transpose) -
      (-B.transpose) * (-A.transpose)
    simp [Matrix.transpose_sub, Matrix.transpose_mul]

def dualSymmetricMatrixAction (A : Matrix I I ℂ) : Module.End ℂ (symmetricMatrices I) :=
  -symmetricMatrixAction A.transpose

def dualSymmetricMatrixLieHom : Matrix I I ℂ →ₗ⁅ℂ⁆ Module.End ℂ (symmetricMatrices I) :=
  symmetricMatrixLieHom.comp negativeTransposeLieHom

theorem dualSymmetricMatrixLieHom_apply (A : Matrix I I ℂ) :
    dualSymmetricMatrixLieHom A = dualSymmetricMatrixAction A := by
  change symmetricMatrixLieHom (-A.transpose) = -symmetricMatrixLieHom A.transpose
  exact map_neg symmetricMatrixLieHom A.transpose

@[simp] theorem dualSymmetricMatrixAction_val (A : Matrix I I ℂ) (B : symmetricMatrices I) :
    (dualSymmetricMatrixAction A B).val = -(A.transpose * B.val + B.val * A) := by
  simp [dualSymmetricMatrixAction, symmetricMatrixAction_val]

theorem symmetric_trace_pairing_separating (B : symmetricMatrices I)
    (h : ∀ C : symmetricMatrices I, Matrix.trace (B.val * C.val) = 0) : B = 0 := by
  apply Subtype.ext
  ext i j
  have ht : Matrix.trace (B.val * (symmetricRoot i j).val) = 2 * B.val i j := by
    have hs (a b : I) : Matrix.trace (B.val * Matrix.single a b 1) = B.val b a := by
      change (∑ k : I, (B.val * Matrix.single a b (1 : ℂ) : Matrix I I ℂ) k k) = B.val b a
      have he (k : I) : (B.val * Matrix.single a b (1 : ℂ) : Matrix I I ℂ) k k =
          if k = b then B.val k a else 0 := by
        by_cases hk : k = b
        · subst k; simp
        · rw [if_neg hk]
          exact Matrix.mul_single_apply_of_ne (1 : ℂ) a b k k hk B.val
      simp_rw [he]
      simp
    change Matrix.trace (B.val * (Matrix.single i j 1 + Matrix.single j i 1)) = _
    rw [Matrix.mul_add, Matrix.trace_add, hs, hs, B.property.apply i j, two_mul]
  have he : (2 : ℂ) * B.val i j = 0 := by rw [← ht]; exact h _
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem dualSymmetricMatrixAction_trace_adjoint (A : Matrix I I ℂ)
    (B C : symmetricMatrices I) :
    Matrix.trace ((dualSymmetricMatrixAction A B).val * C.val) +
      Matrix.trace (B.val * (symmetricMatrixAction A C).val) = 0 := by
  rw [dualSymmetricMatrixAction_val, symmetricMatrixAction_val]
  simp only [neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_neg,
    Matrix.trace_add, Matrix.mul_assoc]
  have ht := Matrix.trace_mul_comm A.transpose (B.val * C.val)
  simp only [Matrix.mul_assoc] at ht
  linear_combination -ht

def symmetricTraceToDual : symmetricMatrices I →ₗ[ℂ] Module.Dual ℂ (symmetricMatrices I) where
  toFun B :=
    { toFun C := Matrix.trace (B.val * C.val)
      map_add' C D := by simp [Matrix.mul_add]
      map_smul' c C := by simp }
  map_add' B C := by
    apply LinearMap.ext
    intro D
    simp [Matrix.add_mul]
  map_smul' c B := by
    apply LinearMap.ext
    intro D
    simp

theorem symmetricTraceToDual_injective : Function.Injective (symmetricTraceToDual (I := I)) := by
  intro B C h
  apply sub_eq_zero.mp
  apply symmetric_trace_pairing_separating
  intro D
  change Matrix.trace ((B.val - C.val) * D.val) = 0
  rw [Matrix.sub_mul, Matrix.trace_sub]
  exact sub_eq_zero.mpr (congrArg (fun f : Module.Dual ℂ (symmetricMatrices I) ↦ f D) h)

def symmetricTraceDualEquiv : symmetricMatrices I ≃ₗ[ℂ] Module.Dual ℂ (symmetricMatrices I) :=
  (symmetricTraceToDual (I := I)).linearEquivOfInjective symmetricTraceToDual_injective (by
    let b := Module.finBasis ℂ (symmetricMatrices I)
    exact (b.equivFun.trans b.dualBasis.equivFun.symm).finrank_eq)

@[simp] theorem symmetricTraceDualEquiv_apply (B C : symmetricMatrices I) :
    symmetricTraceDualEquiv B C = Matrix.trace (B.val * C.val) := rfl

theorem symmetricTraceDualEquiv_contragredient (A : Matrix I I ℂ)
    (B C : symmetricMatrices I) :
    symmetricTraceDualEquiv (dualSymmetricMatrixAction A B) C =
      -symmetricTraceDualEquiv B (symmetricMatrixAction A C) := by
  simpa only [symmetricTraceDualEquiv_apply] using
    eq_neg_of_add_eq_zero_left (dualSymmetricMatrixAction_trace_adjoint A B C)

theorem dual_symmetric_singleAction_zero (a b i j : I) (hi : a ≠ i) (hj : a ≠ j) :
    dualSymmetricMatrixAction (Matrix.single a b 1) (symmetricRoot i j) = 0 := by
  simp only [dualSymmetricMatrixAction, Matrix.transpose_single, LinearMap.neg_apply,
    symmetric_singleAction_zero b a i j hi hj, neg_zero]

theorem dual_symmetric_singleAction_square_zero (a b i j : I)
    (hab : a ≠ b) (hij : i ≠ j) :
    (dualSymmetricMatrixAction (Matrix.single a b 1) ^ 2) (symmetricRoot i j) = 0 := by
  simp only [dualSymmetricMatrixAction, Matrix.transpose_single, pow_two,
    Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg]
  simpa only [pow_two, Module.End.mul_apply] using
    symmetric_singleAction_square_zero b a i j (Ne.symm hab) hij

theorem loweredPair_flat_wall_avoids_upper {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (loweredPair μ i j)) (a : Fin n)
    (heq : μ a.castSucc = μ a.succ) : a.castSucc ≠ i ∧ a.castSucc ≠ j := by
  have hab : a.castSucc < a.succ := Fin.castSucc_lt_succ
  have hd := hdom hab.le
  constructor
  · intro h
    rw [h] at heq
    have hbi : a.succ ≠ i := by rw [← h]; exact hab.ne.symm
    by_cases hbj : a.succ = j
    · have hlt : μ a.succ < μ a.castSucc := by simpa only [h, hbj] using hstrip
      rw [h] at hlt
      omega
    · simp only [loweredPair, h, if_true, hij.ne, hbi, hbj, if_false, sub_zero, heq] at hd
      omega
  · intro h
    rw [h] at heq
    have hbj : a.succ ≠ j := by rw [← h]; exact hab.ne.symm
    have hbi : a.succ ≠ i := by
      have hjb : j < a.succ := h ▸ hab
      exact (hij.trans hjb).ne.symm
    simp only [loweredPair, h, if_true, hij.ne.symm, hbi, hbj, if_false, sub_zero, heq] at hd
    omega

theorem loweredPair_root_power_zero {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (loweredPair μ i j)) (a : Fin n) :
    (dualSymmetricMatrixAction (Matrix.single a.castSucc a.succ 1) ^
      ((μ a.castSucc - μ a.succ).toNat + 1)) (symmetricRoot i j) = 0 := by
  have hab : a.castSucc < a.succ := Fin.castSucc_lt_succ
  have hm := hμ hab.le
  by_cases heq : μ a.castSucc = μ a.succ
  · have hs := loweredPair_flat_wall_avoids_upper μ i j hij hstrip hdom a heq
    simpa only [heq, sub_self, Int.toNat_zero, zero_add, pow_one] using
      dual_symmetric_singleAction_zero a.castSucc a.succ i j hs.1 hs.2
  · have hgap : 1 ≤ (μ a.castSucc - μ a.succ).toNat := by omega
    exact Module.End.pow_map_zero_of_le (by omega)
      (dual_symmetric_singleAction_square_zero a.castSucc a.succ i j hab.ne hij.ne)

theorem loweredPair_symmetric_weight {n : ℕ} (μ : Fin n → ℤ) (i j : Fin n) (a : Fin n → ℂ) :
    dualSymmetricMatrixAction (Matrix.diagonal a) (symmetricRoot i j) =
      (∑ k, ((loweredPair μ i j k - μ k : ℤ) : ℂ) * a k) • symmetricRoot i j := by
  simp only [dualSymmetricMatrixAction, Matrix.diagonal_transpose,
    LinearMap.neg_apply, symmetricRoot_weight]
  have hw (k : Fin n) : ((loweredPair μ i j k - μ k : ℤ) : ℂ) =
      -((if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
    simp only [loweredPair]
    split_ifs <;> push_cast <;> ring
  simp_rw [hw, neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib]
  simp
  module

def DualSymmetricPieriConditions {n : ℕ} (μ τ : Fin (n + 1) → ℤ)
    (v : symmetricMatrices (Fin (n + 1))) : Prop :=
  v ≠ 0 ∧
    (∀ a : Fin (n + 1) → ℂ, dualSymmetricMatrixAction (Matrix.diagonal a) v =
      (∑ k, ((τ k - μ k : ℤ) : ℂ) * a k) • v) ∧
    ∀ a : Fin n, (dualSymmetricMatrixAction (Matrix.single a.castSucc a.succ 1) ^
      ((μ a.castSucc - μ a.succ).toNat + 1)) v = 0

theorem loweredPair_symmetric_pieri_conditions {n : ℕ} (μ : Fin (n + 1) → ℤ)
    (hμ : Antitone μ) (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (loweredPair μ i j)) :
    DualSymmetricPieriConditions μ (loweredPair μ i j) (symmetricRoot i j) := by
  exact ⟨symmetricRoot_ne_zero i j, loweredPair_symmetric_weight μ i j,
    loweredPair_root_power_zero μ hμ i j hij hstrip hdom⟩

end ClassicalFPP.SectionFour
