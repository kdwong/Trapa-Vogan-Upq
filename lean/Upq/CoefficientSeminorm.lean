import Upq.Gram
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # A single continuous seminorm for one argument of a sesquilinear form -/

noncomputable section
open Topology Filter
open scoped ComplexConjugate
namespace Upq.Oscillator
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [PolynormableSpace ℂ E]

theorem uniform_seminorm (H : Sesqui E) (hc : Continuous (fun z : E × E ↦ H z.1 z.2)) :
    ∃ p : Seminorm ℂ E, Continuous p ∧
      ∀ y, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖H x y‖ ≤ C * p x := by
  have h : {z : E × E | ‖H z.1 z.2‖ < 1} ∈ 𝓝 ((0:E),(0:E)) :=
    hc.norm.continuousAt (gt_mem_nhds (by simp))
  obtain ⟨U,hU,V,hV,huv⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨⟨s,ε⟩,hε,hp⟩ := (PolynormableSpace.withSeminorms ℂ E).hasBasis_zero_ball.mem_iff.mp hU
  let p := s.sup (fun q : {q : Seminorm ℂ E // Continuous q} ↦ q.val)
  change 0 < ε at hε
  refine ⟨p,Seminorm.continuous_finsetSup fun i _ ↦ i.property,fun y ↦ ?_⟩
  have hy := absorbent_iff_eventually_nhdsNE_zero.mp (absorbent_nhds_zero (𝕜 := ℂ) hV) y
  obtain ⟨z,hz,hzy⟩ := ((show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).and hy).exists
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨(ε * ‖z‖)⁻¹,by positivity,fun x ↦ ?_⟩
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hr' : 0 < r := (apply_nonneg p x).trans_lt hr
  have hx : ((ε/r : ℝ) : ℂ) • x ∈ U := by
    apply hp
    change _ ∈ p.ball 0 ε
    rw [Seminorm.mem_ball_zero,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),div_mul_eq_mul_div,div_lt_iff₀ hr']
    exact mul_lt_mul_of_pos_left hr hε
  have he : ‖H (((ε/r : ℝ) : ℂ) • x) (z • y)‖ < 1 :=
    @huv (((ε/r : ℝ) : ℂ) • x,z • y) ⟨hx,hzy⟩
  rw [H.map_smulₛₗ,LinearMap.smul_apply,map_smul,norm_smul,norm_smul,
    RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_mul_eq_mul_div,div_lt_iff₀ hr',one_mul] at he
  exact le_of_eq_of_le (by ring) he.le

end Upq.Oscillator
end
