import Upq.ResidueLimit

/-! # Regular scalar factors and sums in the compressed inverse -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}
variable {diag above : Prop} {f g : ℕ → ℂ}

theorem ResidueLimit.regular {a : ℂ} (hr : Tendsto r atTop (𝓝 0))
    (hf : Tendsto f atTop (𝓝 a)) : ResidueLimit diag above r f := by
  refine ⟨id,0,strictMono_id,?_,fun _ ↦ le_rfl,fun _ ↦ rfl⟩
  have h : Tendsto (fun k ↦ (r k : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  simpa only [id_eq,zero_mul] using h.mul hf

theorem ResidueLimit.affine {p q : ℕ → ℝ} {a b : ℝ} {u : ℂ}
    (hf : ResidueLimit diag above r f) (hr : Tendsto r atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 a)) (hq : Tendsto q atTop (𝓝 b)) (hb : 0 ≤ b)
    (he : ∀ k, g k = (p k : ℂ)*u + (q k : ℂ)*f k) :
    ResidueLimit diag above r g := by
  obtain ⟨φ,c,hφ,hc,hd,ht⟩ := hf
  refine ⟨φ,(b:ℂ)*c,hφ,?_,fun h ↦ ?_,fun h ↦ by rw [ht h,mul_zero]⟩
  · have h₀ : Tendsto (fun k ↦ (r (φ k) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto _).comp (hr.comp hφ.tendsto_atTop)
    have h₁ := (Complex.continuous_ofReal.tendsto _).comp (hp.comp hφ.tendsto_atTop)
    have h₂ := (Complex.continuous_ofReal.tendsto _).comp (hq.comp hφ.tendsto_atTop)
    have h := (h₀.mul (h₁.mul (tendsto_const_nhds (x := u)))).add (h₂.mul hc)
    rw [zero_mul,zero_add] at h
    apply h.congr
    intro k
    simp only [Function.comp_apply,he]
    ring
  · rw [Complex.re_ofReal_mul]
    exact mul_nonneg hb (hd h)

end Upq.Hermitian
