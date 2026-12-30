import Upq.UnitDirections

/-! # Homogeneous coordinates for a sequence of vectors -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem normalized_limit (x : ℕ → V) :
    ∃ (φ : ℕ → ℕ) (b : ℕ → ℂ) (v : V) (a : ℂ), StrictMono φ ∧
      Tendsto (fun k ↦ b k • x (φ k)) atTop (𝓝 v) ∧ Tendsto b atTop (𝓝 a) ∧
      (a = 0 → v ≠ 0) := by
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  let d (k : ℕ) : ℂ := (‖(x k,(1:ℂ))‖⁻¹ : ℝ)
  let f (k : ℕ) : V × ℂ := d k • (x k,(1:ℂ))
  have hf (k : ℕ) : f k ∈ Metric.sphere 0 1 := by
    have hp : (x k,(1:ℂ)) ≠ 0 := by simp
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [f,d,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)
  obtain ⟨⟨v,a⟩,h,φ,hm,ht⟩ := (isCompact_sphere _ _).tendsto_subseq hf
  rw [nhds_prod_eq] at ht
  refine ⟨φ,d ∘ φ,v,a,hm,ht.fst,?_,?_⟩
  · simpa only [Function.comp_def,f,Prod.smul_snd,smul_eq_mul,mul_one] using ht.snd
  · rintro rfl rfl
    simp at h

end Upq.Hermitian
