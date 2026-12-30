import Upq.FullSummand
import Upq.MetricSolve

/-! # The positive auxiliary form and simultaneous solvability in Lemma 12.3 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

variable [FiniteDimensional ℂ V]
open Set


def T : Module.End ℂ (Fixed (tail J)) :=
  h.C 1 * h.Z + (d+1 : ℂ)⁻¹ • (h.C (-d) * h.R)

variable (hr : ∀ t ∈ Ioo (0:ℝ) 1, Function.Injective (B 0 (-t)))
include h

omit [FiniteDimensional ℂ V] in
theorem T_R (x : Fixed (tail J)) : h.T (h.R x) = h.C (-d) (h.R x) := by
  simp only [T,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,h.Z_R,map_zero,
    zero_add,h.R_twice,map_smul,inv_smul_smul₀ (rank_ne d)]

theorem right_positive :
    (compress (Fixed (tail J)) H * h.S * h.T * h.R).IsPositive := by
  have he : h.T * h.R = h.C (-d) * h.R := LinearMap.ext h.T_R
  rw [mul_assoc _ h.T,he,← mul_assoc]
  exact h.full_positive

include hr

theorem sum_positive : (compress (Fixed (tail J)) H * h.S * h.T).IsPositive := by
  rw [T,mul_add,← mul_assoc,mul_smul_comm,← mul_assoc]
  apply (h.negative_part hr).add
  refine ⟨IsSymmetric.smul (by simp) h.full_positive.1,fun x ↦ ?_⟩
  rw [LinearMap.smul_apply,inner_smul_left,← show Complex.ofReal ((d+1:ℝ)⁻¹) = (d+1:ℂ)⁻¹ by simp,
    Complex.conj_ofReal,show (RCLike.re : ℂ → ℝ) = Complex.re from rfl,Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (h.full_positive.2 x)

theorem extra_zero {w : Fixed (tail J)}
    (hz : (compress (Fixed (tail J)) H * h.S * h.T) w = 0) :
    H (laterProduct B (h.T w).val) = 0 ∧ H (products B (symmetrize J w.val)) = 0 := by
  refine ⟨compress_zero h.metric (x := h.S (h.T w)) hz,?_⟩
  have he := adjoint_radical (h.sum_positive hr).1 h.right_positive.1 hz
  rw [Module.End.mul_apply,h.T_R] at he
  rw [← h.at_last]
  exact compress_zero h.metric he

theorem extra_solve {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) (x : Fixed (tail J)) :
    ∃ y : Fixed (tail J),
                           let w := h.T y + (m:ℂ) • h.R y + (s:ℂ) • y - x
                           H (laterProduct B (h.T w).val) = 0 ∧
                           H (products B (symmetrize J w.val)) = 0 := by
  obtain ⟨y,he⟩ := solve_perturbed h.later_positive (h.sum_positive hr) h.right_positive hm hs x
  exact ⟨y,h.extra_zero hr he⟩

end Fusion
end Upq.Hermitian
