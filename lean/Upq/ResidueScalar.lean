import Upq.ResidueVector

/-! # Vanishing of the scalar residue and orthogonality to the kernel -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}

theorem residue_scalar_nonnegative (hs : B.IsSymmetric) (hb : ker H ≤ ker B)
    (hc : ker H ≤ ker C) (hw : ∀ v, H v = 0 → ⟪w,v⟫_ℂ = 0)
    (hp : ∀ v, H v ≠ 0 → 0 < (⟪C v,v⟫_ℂ).re)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (he : ∀ k, B (y k) + (r k : ℂ) • C (y k) + (r k : ℂ)^2 • H (y k) = w) :
    ∃ (φ : ℕ → ℕ) (a : ℝ), StrictMono φ ∧
      Tendsto (fun k ↦ r (φ k) * (⟪w,y (φ k)⟫_ℂ).re) atTop (𝓝 a) ∧
      0 ≤ a ∧ (a = 0 ↔ ∀ v, B v = 0 → ⟪w,v⟫_ℂ = 0) := by
  choose x hx v hv heq using fun k ↦ Submodule.mem_sup.mp
    (show y k ∈ ker H ⊔ (ker H)ᗮ by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      exact Submodule.mem_top)
  have h₁ : Tendsto (fun k ↦ (r k : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  have h₂ (k) : B (v k) + (r k : ℂ) • C (v k) + (r k : ℂ)^2 • H (v k) = w := by
    have h := he k
    rw [← heq k,map_add,map_add,map_add,show B (x k) = 0 from hb (hx k),
      show C (x k) = 0 from hc (hx k),show H (x k) = 0 from hx k,
      zero_add,zero_add,zero_add] at h
    exact h
  obtain ⟨φ,u,hφ,hu,hB,hC,hu'⟩ := residue_vector hs hp h₁
    (fun k ↦ Complex.ofReal_ne_zero.mpr (hn k)) hv h₂
  refine ⟨φ,(⟪w,u⟫_ℂ).re,hφ,?_,?_⟩
  · have ht := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := w)).inner (𝕜 := ℂ) hu)
    apply ht.congr
    intro k
    simp only [Function.comp_apply,inner_smul_right,Complex.re_ofReal_mul,← heq (φ k),
      inner_add_right,hw _ (hx _),zero_add]
  have h₃ : ⟪C u,u⟫_ℂ = ⟪w,u⟫_ℂ := by
    rw [← inner_conj_symm (C u) u,hC u hB,inner_conj_symm]
  refine ⟨?_,?_⟩
  · rw [← h₃]
    by_cases hn' : H u = 0
    · rw [show C u = 0 from hc hn',inner_zero_left,Complex.zero_re]
    · exact (hp u hn').le
  constructor
  · intro hz z hz'
    have h₄ : H u = 0 := by
      by_contra h₄
      exact (hp u h₄).ne' ((congrArg Complex.re h₃).trans hz)
    have h₅ : u = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hu' _ h₄)
    rw [← inner_conj_symm w z,← hC z hz',h₅,map_zero,inner_zero_right,map_zero]
  · intro h
    rw [h u hB,Complex.zero_re]

end Upq.Hermitian
