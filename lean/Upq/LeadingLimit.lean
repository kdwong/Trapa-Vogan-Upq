import Upq.LeadingSign

/-! # Leading coefficients when the two counts agree or differ by one -/

noncomputable section
open Filter Topology
namespace Upq.Angular
variable {r : ℕ → ℝ} {D : Rows} {s : ℤ}

theorem leading_limit (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    {d : ℕ} (hd : occurrences D s = occurrences D (s-1)+d) :
    Tendsto (fun k ↦ (r k)^d * ratio D (s+r k)) atTop (𝓝 (leadingRatio D s)) := by
  obtain ⟨hf,_⟩ := residual_regular (endpoints D) (s-1)
  obtain ⟨hg,hg'⟩ := residual_regular (endpoints D) s
  have ht := ((hf.tendsto _).comp hr).div ((hg.tendsto _).comp hr) hg'
  refine ht.congr (fun k ↦ ?_)
  rw [Pi.div_apply,Function.comp_apply,Function.comp_apply,ratio_factor,hd,pow_add,
    ← mul_div_assoc,← mul_assoc,mul_comm ((r k)^d)]
  exact (mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ (hn k))
    (pow_ne_zero _ (hn k)))).symm

theorem regular_ratio_limit (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (hd : occurrences D s = occurrences D (s-1)) :
    Tendsto (fun k ↦ ratio D (s+r k)) atTop (𝓝 (leadingRatio D s)) := by
  simpa only [pow_zero,one_mul] using leading_limit hr hn (D := D) (s := s) (d := 0) hd

theorem simple_ratio_limit (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (hd : occurrences D s = occurrences D (s-1)+1) :
    Tendsto (fun k ↦ r k * ratio D (s+r k)) atTop (𝓝 (leadingRatio D s)) := by
  simpa only [pow_one] using leading_limit hr hn hd

end Upq.Angular
