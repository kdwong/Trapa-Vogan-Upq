import Upq.TwoBlocks

/-! # Elimination at a negative spectral value in equation (50) -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {H P : Module.End ℂ V} {F : Module.End ℂ W} {R : V →ₗ[ℂ] W} {T : W →ₗ[ℂ] V}
    {p : W} {q : V} {a c s : ℝ}

theorem rectangle_eliminate (he : ∀ v, H (T v) = T (F v))
    (h₁ : F ((a:ℂ) • ((c:ℂ) • p - R q) + (s:ℂ) • p) = 0)
    (h₂ : H (P q - T ((c:ℂ) • p - R q) + (s:ℂ) • q) = 0) :
    H (eliminated P (T.comp R) a c s q) = 0 := by
  have hh : eliminated P (T.comp R) a c s q =
      ((a:ℂ)*c+s) • (P q - T ((c:ℂ) • p - R q) + (s:ℂ) • q) +
      (c:ℂ) • T ((a:ℂ) • ((c:ℂ) • p - R q) + (s:ℂ) • p) := by
    simp only [eliminated_apply,comp_apply,map_add,map_sub,map_smul]
    module
  rw [hh,map_add,map_smul,map_smul,h₂,he,h₁,map_zero,smul_zero,smul_zero,add_zero]

theorem rectangle_pair {y : V} (hac : 0 ≤ a*c) (hs : 0 < s)
    (hp : 0 ≤ (⟪H (P q),y⟫_ℂ).re) (hq : 0 ≤ (⟪H q,y⟫_ℂ).re)
    (hr : 0 ≤ (⟪H (T (R q)),y⟫_ℂ).re)
    (hz : H (eliminated P (T.comp R) a c s q) = 0) :
    (⟪H q,y⟫_ℂ).re = 0 := by
  have h := congrArg (fun v ↦ (⟪v,y⟫_ℂ).re) hz
  simp only [eliminated_apply,comp_apply,map_add,map_smul,inner_add_left,inner_smul_left,
    Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.add_re,
    Complex.re_ofReal_mul,inner_zero_left,Complex.zero_re] at h
  by_contra hn
  have h₁ := mul_pos hs (lt_of_le_of_ne hq (Ne.symm hn))
  exact (add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_nonneg_of_pos hac hs)
    (add_pos_of_nonneg_of_pos hp h₁)) (mul_nonneg hs.le hr)).ne' h

theorem rectangle_null (hac : 0 ≤ a*c) (hs : 0 < s)
    (hp : 0 ≤ (⟪H (P q),q⟫_ℂ).re) (hq : 0 ≤ (⟪H q,q⟫_ℂ).re)
    (hr : 0 ≤ (⟪H (T (R q)),q⟫_ℂ).re)
    (hz : H (eliminated P (T.comp R) a c s q) = 0) :
    (⟪H q,q⟫_ℂ).re = 0 :=
  rectangle_pair hac hs hp hq hr hz

theorem rectangle_first (hac : 0 ≤ a*c) (hs : 0 < s)
    (h₁ : F ((a:ℂ) • ((c:ℂ) • p - R q) + (s:ℂ) • p) = 0) (hr : F (R q) = 0) :
    F p = 0 := by
  have hn : (a:ℂ)*c+s ≠ 0 := by exact_mod_cast (add_pos_of_nonneg_of_pos hac hs).ne'
  rw [map_add,map_smul,map_sub,map_smul,hr,sub_zero,map_smul,smul_smul,← add_smul] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left hn

end Upq.Hermitian
