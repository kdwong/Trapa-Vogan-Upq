import Upq.ExtraPencil

/-! # The two summands of the space symmetric in the original positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

open Set


def R : Module.End ℂ (Fixed (tail J)) := 1 + h.E

def Z : Module.End ℂ (Fixed (tail J)) := 1 - (d+1 : ℂ)⁻¹ • h.R

theorem rank_ne (d : ℕ) : (d+1 : ℂ) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero d

include h

theorem R_val (x : Fixed (tail J)) : (h.R x).val = symmetrize J x.val := rfl

theorem R_twice (x : Fixed (tail J)) : h.R (h.R x) = (d+1:ℂ) • h.R x :=
  Subtype.ext (symmetrize_full (h.symmetrize_fixed x.property))

theorem Z_apply (x : Fixed (tail J)) : h.Z x = x - (d+1 : ℂ)⁻¹ • h.R x := rfl

theorem R_Z (x : Fixed (tail J)) : h.R (h.Z x) = 0 := by
  rw [h.Z_apply,map_sub,map_smul,h.R_twice,inv_smul_smul₀ (rank_ne d),sub_self]

theorem Z_R (x : Fixed (tail J)) : h.Z (h.R x) = 0 := by
  rw [h.Z_apply,h.R_twice,inv_smul_smul₀ (rank_ne d),sub_self]

variable [FiniteDimensional ℂ V]

theorem R_symmetric : (compress (Fixed (tail J)) H * h.R).IsSymmetric := by
  intro x y
  rw [Module.End.mul_apply,Module.End.mul_apply,compress_form,compress_right,h.R_val,h.R_val]
  have he : ⟪H (extraSum J x.val),y.val⟫_ℂ = ⟪x.val,H (extraSum J y.val)⟫_ℂ :=
    h.extra_symmetric x.val y.val
  simp only [symmetrize,LinearMap.add_apply,Module.End.one_apply,map_add,inner_add_left,
    inner_add_right,he,h.metric.1 x.val]

theorem Z_symmetric : (compress (Fixed (tail J)) H * h.Z).IsSymmetric := by
  have he := h.R_symmetric
  rw [Z,mul_sub,mul_one,mul_smul_comm]
  exact (compress_symm _ h.metric.1).sub (IsSymmetric.smul (by simp) he)

theorem negative_part (hr : ∀ t ∈ Ioo (0:ℝ) 1, Function.Injective (B 0 (-t))) :
    (compress (Fixed (tail J)) H * h.S * h.C 1 * h.Z).IsPositive := by
  apply (h.pencil_extra hr).projected h.Z_symmetric
  · intro x
    have hz : h.Z x + h.E (h.Z x) = 0 := h.R_Z x
    rw [LinearMap.neg_apply,← add_eq_zero_iff_neg_eq]
    exact (add_comm _ _).trans hz
  · intro x hx
    have he : h.R x = 0 := by
      change x + h.E x = 0
      rw [add_comm,add_eq_zero_iff_neg_eq]
      exact hx
    rw [h.Z_apply,he,smul_zero,sub_zero]

end Fusion
end Upq.Hermitian
