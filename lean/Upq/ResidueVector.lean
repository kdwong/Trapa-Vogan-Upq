import Upq.LeadingRelation
import Mathlib.Tactic.Module

/-! # A limiting vector for a polynomial inverse on the quotient -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℂ} {y : ℕ → V} {w : V}

theorem residue_vector (hs : B.IsSymmetric)
    (hp : ∀ v, H v ≠ 0 → 0 < (⟪C v,v⟫_ℂ).re)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (hy : ∀ k, y k ∈ (ker H)ᗮ)
    (he : ∀ k, B (y k) + r k • C (y k) + r k ^ 2 • H (y k) = w) :
    ∃ (φ : ℕ → ℕ) (u : V), StrictMono φ ∧
      Tendsto (fun k ↦ r (φ k) • y (φ k)) atTop (𝓝 u) ∧
      B u = 0 ∧ (∀ v, B v = 0 → ⟪v,C u⟫_ℂ = ⟪v,w⟫_ℂ) ∧ u ∈ (ker H)ᗮ := by
  obtain ⟨φ,b,v,a,hm,hv,ha,hne⟩ := normalized_limit (fun k ↦ r k • y k)
  have hm' : v ∈ (ker H)ᗮ := (ker H)ᗮ.closed_of_finiteDimensional.mem_of_tendsto hv
    (Eventually.of_forall fun k ↦ (ker H)ᗮ.smul_mem _ ((ker H)ᗮ.smul_mem _ (hy _)))
  have eqn (k) : B (b k • r (φ k) • y (φ k)) = r (φ k) •
      (b k • w - C (b k • r (φ k) • y (φ k)) - r (φ k) • H (b k • r (φ k) • y (φ k))) := by
    rw [← he (φ k)]
    simp only [map_smul]
    module
  obtain ⟨hB,hC⟩ := leading_relation hs (hr.comp hm.tendsto_atTop) (fun k ↦ hn (φ k)) ha hv eqn
  have ha' : a ≠ 0 := by
    intro h
    have h₁ := hC v hB
    rw [h,zero_mul] at h₁
    have h₂ : H v = 0 := by
      by_contra h₂
      have h₃ := hp v h₂
      rw [← inner_conj_symm (C v) v,h₁,map_zero,Complex.zero_re] at h₃
      exact lt_irrefl _ h₃
    exact hne h (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hm' _ h₂))
  have ht : Tendsto (fun k ↦ r (φ k) • y (φ k)) atTop (𝓝 (a⁻¹ • v)) := by
    refine (ha.inv₀ ha' |>.smul hv).congr' ?_
    filter_upwards [ha.eventually_ne ha'] with k hk
    exact inv_smul_smul₀ hk _
  refine ⟨φ,a⁻¹ • v,hm,ht,?_,?_,(ker H)ᗮ.smul_mem _ hm'⟩
  · rw [map_smul,hB,smul_zero]
  · intro x hx
    rw [map_smul,inner_smul_right,hC x hx,inv_mul_cancel_left₀ ha']

end Upq.Hermitian
