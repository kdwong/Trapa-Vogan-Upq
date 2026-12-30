import AlgebraicFPP.SpectralBlockStability

/-! The contribution of all higher indices to a single matrix multiplication. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)

namespace Cut

variable {J : Cut I} {E : Matrix I I (Module.End ℝ Y)} {t : ℝ[X] →ₗ[ℝ] ℝ} {v : Y}

theorem Initial.upper_sum (h : J.Initial E t v) (he : Covariant E E)
    (p : ℝ[X]) {i j : I} (hi : i ∈ J.axes) (hj : j ∈ J.axes) :
    (∑ k ∈ J.high, E i k (aeval E p k j v)) =
      (J.high.card : ℝ) • (aeval E p i j v) -
        (if i = j then t p • v else 0) := by
  have e (k) (hk : k ∈ J.high) : E i k (aeval E p k j v) =
      aeval E p i j v - (if i = j then aeval E p k k v else 0) := by
    have hk' := DFunLike.congr_fun (he.polynomial p i k k j) v
    rw [comm_apply,h.high i hi k hk,map_zero,sub_zero,if_pos rfl,LinearMap.sub_apply] at hk'
    split_ifs at hk' ⊢ <;> simpa using hk'
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  split_ifs
  · rw [← h.trace p,principalTrace,LinearMap.sum_apply]
  · rw [sum_const_zero]

theorem Initial.recurrence (h : J.Initial E t v) (he : Covariant E E)
    (p : ℝ[X]) {i j : I} (hi : i ∈ J.axes) (hj : j ∈ J.axes) :
    aeval E (X*p) i j v =
      (∑ k ∈ J.axes, E i k (aeval E p k j v)) +
        ((J.high.card : ℝ) • (aeval E p i j v) - (if i = j then t p • v else 0)) := by
  rw [map_mul,aeval_X,Matrix.mul_apply,LinearMap.sum_apply,← h.upper_sum he p hi hj,
    ← sum_union J.disjoint]
  simp only [Module.End.mul_apply]
  symm
  apply sum_subset (subset_univ _)
  intro k _ hk
  rw [mem_union,not_or] at hk
  rw [h.low p k hk.1 hk.2 j hj,map_zero]

end Cut

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
