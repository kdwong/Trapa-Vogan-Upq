import Upq.GridVacuumBlocks

/-! # The determinant normalization agrees with the infinitesimal vacuum action -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable {M : LieMatrix p q} (g : RealGroup p q) (hr : RealTangent M)

include hr

theorem drift_trace (hd : (r:ℤ)-s = a-b) :
    drift a r s g M =
      -(a:ℂ) * M.toBlocks₁₁.trace - b * M.toBlocks₂₂.trace +
      r * conj ((graph g).toBlocks₂₁ * M.toBlocks₁₂).trace +
      s * ((graph g).toBlocks₂₁ * M.toBlocks₁₂).trace := by
  have hc : conj M.toBlocks₂₂.trace = -M.toBlocks₂₂.trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.toBlocks₂₂,Matrix.of_apply,map_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hr,sign_sq,neg_mul,one_mul]
  have ht : M.trace = M.toBlocks₁₁.trace + M.toBlocks₂₂.trace :=
    Fintype.sum_sum_type (fun i ↦ M i i)
  have he : (r:ℂ)-s = a-b := by exact_mod_cast hd
  rw [drift,traceLower,ht,map_sub,hc]
  linear_combination M.toBlocks₂₂.trace * he

theorem vac_sum (hd : (r:ℤ)-s = a-b) :
    (∑ c, ∑ d, conj (M c d) * vac a b g r s c d) =
    correction g a b r * drift a r s g M := by
  rw [drift_trace g hr hd]
  let z := correction g a b r
  let w := ((graph g).toBlocks₂₁ * M.toBlocks₁₂).trace
  have hp : (∑ i, ∑ k, conj (M (.inl i) (.inr k)) * vac a b g r s (.inl i) (.inr k)) =
      r * conj w * z := by
    simp only [w,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.toBlocks₂₁,Matrix.toBlocks₁₂,
      map_sum,map_mul,mul_sum,sum_mul,vac_forward _ _ _ _ _ hd]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by dsimp [z]; ring
  have hn : (∑ k, ∑ i, conj (M (.inr k) (.inl i)) * vac a b g r s (.inr k) (.inl i)) =
      s * w * z := by
    simp only [w,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.toBlocks₂₁,Matrix.toBlocks₁₂,
      mul_sum,sum_mul,vac_backward _ _ _ _ _ hd]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    rw [hr]; simp [sign,z]; ring
  simp only [Fintype.sum_sum_type,sum_add_distrib]
  rw [hp,hn]
  have hii (i) : conj (M i i) = -M i i := by rw [hr,sign_sq,neg_mul,one_mul]
  simp only [vac_upper _ _ _ _ hd,vac_lower _ _ _ _ hd,mul_ite,mul_zero,sum_ite_eq,mem_univ,
    if_true,hii,← sum_mul,sum_neg_distrib]
  simp only [w,z,Matrix.trace,Matrix.diag_apply,Matrix.toBlocks₁₁,Matrix.toBlocks₂₂,Matrix.of_apply]
  ring

end Upq.Oscillator.Grid
end
