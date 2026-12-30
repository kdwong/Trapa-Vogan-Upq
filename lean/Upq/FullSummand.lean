import Upq.SymmetricSplit
import Upq.RotateProduct

/-! # Positivity on the completely symmetric summand -/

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


include h

omit [FiniteDimensional ℂ V] in
theorem at_last (x : Fixed (tail J)) :
    (h.S (h.C (-d) (h.R x))).val = products B (symmetrize J x.val) := by
  change laterProduct B (B 0 (- - (d : ℝ)) (symmetrize J x.val)) = _
  rw [neg_neg,h.last_product (h.symmetrize_fixed x.property)]

theorem full_pairing (x y : Fixed (tail J)) :
    (d+1:ℂ) * ⟪(compress (Fixed (tail J)) H * h.S * h.C (-d) * h.R) x,y⟫_ℂ =
    ⟪H (products B (symmetrize J x.val)),symmetrize J y.val⟫_ℂ := by
  let u := h.S (h.C (-d) (h.R x))
  have he : h.R u = (d+1:ℂ) • u := by
    apply Subtype.ext
    rw [h.R_val]
    apply symmetrize_full
    rw [show u.val = _ from h.at_last x]
    exact h.preserves (h.symmetrize_fixed x.property)
  have hh := h.R_symmetric u y
  rw [Module.End.mul_apply,Module.End.mul_apply,he,map_smul,inner_smul_left] at hh
  simp only [map_add,map_natCast,map_one] at hh
  refine hh.trans ?_
  rw [compress_right,← h.metric.1,h.R_val,show u.val = _ from h.at_last x]

theorem full_positive :
    (compress (Fixed (tail J)) H * h.S * h.C (-d) * h.R).IsPositive := by
  refine ⟨fun x y ↦ ?_,fun x ↦ ?_⟩
  · apply mul_left_cancel₀ (rank_ne d)
    rw [h.full_pairing]
    have he := congrArg (starRingEnd ℂ) (h.full_pairing y x)
    simp only [map_mul,map_add,map_natCast,map_one,inner_conj_symm] at he
    rw [h.hermitian (h.symmetrize_fixed x.property) (h.symmetrize_fixed y.property)]
    exact he.symm
  · have hh := h.nonnegative (h.symmetrize_fixed x.property)
    rw [← h.full_pairing,← show ((d+1:ℝ):ℂ) = (d+1:ℂ) by simp,Complex.re_ofReal_mul] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity)

end Fusion
end Upq.Hermitian
