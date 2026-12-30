import ClassicalFPP.SectionFourMatrixShiftedCharacter
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Trace

/-! The adjoint half-trace for the standard lower triangular algebra. -/

noncomputable section
open Matrix LieAlgebra
open scoped BigOperators Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)

/-- Diagonal adjoint action in the actual lower matrix-unit basis. -/
def matrixLowerCartanAction (H : matrixDiagonalLie n) : Module.End ℂ (matrixLowerStrictLie n) :=
  (matrixLowerBasis n).constr ℂ
    (fun b ↦ matrixLowerWeight n b H • matrixLowerBasis n b)

@[simp] theorem matrixLowerCartanAction_basis (H : matrixDiagonalLie n) (b : MatrixLowerIndex n) :
    matrixLowerCartanAction n H (matrixLowerBasis n b) =
      matrixLowerWeight n b H • matrixLowerBasis n b := by
  simp [matrixLowerCartanAction]

/-- This basis action is the original matrix commutator. -/
theorem matrixLowerCartanAction_val (H : matrixDiagonalLie n) (X : matrixLowerStrictLie n) :
    (matrixLowerCartanAction n H X : Matrix (Fin n) (Fin n) ℂ) = ⁅H.val, X.val⁆ := by
  have he : (matrixLowerStrictLie n).incl.toLinearMap.comp (matrixLowerCartanAction n H) =
      (LieAlgebra.ad ℂ (Matrix (Fin n) (Fin n) ℂ) H.val).comp
        (matrixLowerStrictLie n).incl.toLinearMap := by
    apply (matrixLowerBasis n).ext
    intro b
    change (matrixLowerCartanAction n H (matrixLowerBasis n b) : Matrix (Fin n) (Fin n) ℂ) = _
    rw [matrixLowerCartanAction_basis]
    exact (matrixLowerBasis_weight n b H).symm
  exact LinearMap.congr_fun he X

/-- The lower nilpotent adjoint half-trace is the negative standard half-sum. -/
theorem matrixLowerCartanAction_half_trace (H : matrixDiagonalLie n) :
    (1 / 2 : ℂ) * LinearMap.trace ℂ (matrixLowerStrictLie n) (matrixLowerCartanAction n H) =
      matrixRowWeight n (fun i ↦ -matrixStandardRho n i) H := by
  have hm : LinearMap.toMatrix (matrixLowerBasis n) (matrixLowerBasis n)
      (matrixLowerCartanAction n H) = Matrix.diagonal (fun b ↦ matrixLowerWeight n b H) := by
    ext b c
    by_cases hbc : b = c
    · subst c
      simp [LinearMap.toMatrix_apply, matrixLowerCartanAction_basis]
    · simp [LinearMap.toMatrix_apply, matrixLowerCartanAction_basis,
        Matrix.diagonal_apply, Finsupp.single_apply, hbc, Ne.symm hbc]
  have ht : LinearMap.trace ℂ (matrixLowerStrictLie n) (matrixLowerCartanAction n H) =
      ∑ b : MatrixLowerIndex n, matrixLowerWeight n b H := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (matrixLowerBasis n), hm]
    simp
  have hs : (∑ b : MatrixLowerIndex n, matrixLowerWeight n b H) =
      ∑ i : Fin n, ∑ j : Fin n with j < i, (H.val i i - H.val j j) := by
    let f : Fin n × Fin n → ℂ := fun p ↦ H.val p.1 p.1 - H.val p.2 p.2
    have he : (∑ b : MatrixLowerIndex n, f b.val) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), f p :=
      (Finset.sum_subtype (p := fun p : Fin n × Fin n ↦ p.2 < p.1)
        _ (by simp) f).symm
    exact he.trans (by simp only [Finset.sum_filter, Fintype.sum_prod_type, f])
  have hswap : (∑ i : Fin n, ∑ j : Fin n with j < i, H.val j j) =
      ∑ i : Fin n, ∑ j : Fin n with i < j, H.val i i := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  have hsum : (∑ i : Fin n, ∑ j : Fin n with j < i, (H.val i i - H.val j j)) =
      ∑ i : Fin n, (-2 * matrixStandardRho n i) * H.val i i := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hL : Finset.univ.filter (fun j : Fin n ↦ j < i) = Finset.Iio i := by ext j; simp
    have hU : Finset.univ.filter (fun j : Fin n ↦ i < j) = Finset.Ioi i := by ext j; simp
    simp only [hL, hU, Finset.sum_const, Fin.card_Iio, Fin.card_Ioi, nsmul_eq_mul]
    have hi : i.val ≤ n - 1 := by omega
    have hn : 1 ≤ n := by omega
    rw [Nat.cast_sub hi, Nat.cast_sub hn]
    unfold matrixStandardRho
    ring
  rw [ht, hs, hsum, Finset.mul_sum]
  change (∑ i : Fin n, (1 / 2 : ℂ) * ((-2 * matrixStandardRho n i) * H.val i i)) =
    ∑ i : Fin n, (-matrixStandardRho n i) * H.val i i
  apply Finset.sum_congr rfl
  intro i _
  ring

end ClassicalFPP.SectionFour
