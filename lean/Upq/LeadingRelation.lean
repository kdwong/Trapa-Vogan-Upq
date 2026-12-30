import Upq.NormalizedLimit

/-! # The leading relation for an inverse at a real singularity -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {B C H : Module.End ℂ V} {r d : ℕ → ℂ} {x : ℕ → V} {u w : V} {a : ℂ}

theorem leading_relation (hs : B.IsSymmetric)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (hd : Tendsto d atTop (𝓝 a)) (hx : Tendsto x atTop (𝓝 u))
    (he : ∀ k, B (x k) = r k • (d k • w - C (x k) - r k • H (x k))) :
    B u = 0 ∧ ∀ v, B v = 0 → ⟪v,C u⟫_ℂ = a * ⟪v,w⟫_ℂ := by
  have hc := (C.continuous_of_finiteDimensional.tendsto _).comp hx
  have hh := (H.continuous_of_finiteDimensional.tendsto _).comp hx
  have ht : Tendsto (fun k ↦ d k • w - C (x k) - r k • H (x k))
      atTop (𝓝 (a • w - C u)) := by
    simpa only [zero_smul,sub_zero,Function.comp_def] using
      (((hd.smul (tendsto_const_nhds (x := w))).sub hc).sub (hr.smul hh))
  constructor
  · have h₀ := (B.continuous_of_finiteDimensional.tendsto _).comp hx
    simp only [Function.comp_def,he] at h₀
    simpa only [zero_smul] using tendsto_nhds_unique h₀ (hr.smul ht)
  intro v hv
  have hv' (k) : ⟪v,d k • w - C (x k) - r k • H (x k)⟫_ℂ = 0 := by
    have he' := hs v (x k)
    rw [he,hv,inner_zero_left,inner_smul_right] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left (hn k)
  have h₁ := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) ht
  simp only [hv',inner_sub_right,inner_smul_right] at h₁
  exact (sub_eq_zero.mp (tendsto_nhds_unique h₁ tendsto_const_nhds)).symm

end Upq.Hermitian
