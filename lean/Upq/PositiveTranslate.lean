import Upq.Comparison

/-! # Removing a positive factor from a Hermitian form -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {H K : Module.End ℂ V}

theorem translate_onto {a : ℝ} (ha : 0 < a) (hk : ∀ x, 0 ≤ (⟪K x,x⟫_ℂ).re) :
    Function.Surjective ⇑(K + (a : ℂ) • (1 : Module.End ℂ V)) := by
  apply LinearMap.surjective_of_injective
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hpos : 0 < (⟪x,x⟫_ℂ).re := lt_of_lt_of_eq
    (pow_pos (norm_pos_iff.mpr hne) _) (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  have he := congrArg (fun y ↦ (⟪y,x⟫_ℂ).re) hx
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,inner_add_left,
    inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,
    inner_zero_left,Complex.zero_re] at he
  exact (add_pos_of_nonneg_of_pos (hk x) (mul_pos ha hpos)).ne' he

theorem one_translate_onto {d : ℝ} (hd : 0 ≤ d) (hk : ∀ x, 0 ≤ (⟪K x,x⟫_ℂ).re) :
    Function.Surjective ⇑(1 + K + (d : ℂ) • (1 : Module.End ℂ V)) := by
  rw [add_comm 1 K,add_assoc,← one_smul ℂ (1 : Module.End ℂ V),smul_smul,mul_one,
    ← add_smul,← Complex.ofReal_one,← Complex.ofReal_add]
  exact translate_onto (add_pos_of_pos_of_nonneg zero_lt_one hd) hk

theorem cancel_one_add (hh : H.IsSymmetric) (hs : (H*K).IsSymmetric)
    (hk : ∀ x, 0 ≤ (⟪K x,x⟫_ℂ).re)
    (h : ∀ x, 0 ≤ (⟪H (K x),x⟫_ℂ).re + (⟪H (K x),K x⟫_ℂ).re) :
    (H*K).IsPositive := by
  refine comparison (G := 1) (m := 1) hh hs (by rwa [mul_one]) ?_ ?_ ?_
  · intro d hd
    simpa only [add_zero] using one_translate_onto (K := (0 : Module.End ℂ V)) hd
      (by simp)
  · intro d hd
    have he : (1 : Module.End ℂ V) + (d : ℂ) • (1 : Module.End ℂ V) =
        ((1+d : ℝ) : ℂ) • (1 : Module.End ℂ V) := by
      rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
    rw [he,smul_smul,← Complex.ofReal_mul]
    have hd' := add_pos_of_pos_of_nonneg zero_lt_one hd
    exact translate_onto (mul_pos hd' hd') hk
  · intro x y he
    rw [Module.End.one_apply] at he
    rw [he,one_mul,add_comm]
    exact h x

end Upq.Hermitian
