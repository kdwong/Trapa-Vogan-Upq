import Upq.GramQuotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Unit directions perpendicular to a common radical -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def directions (N : Submodule ℂ V) : Set V := (Nᗮ : Set V) ∩ Metric.sphere 0 1

theorem compact_directions (N : Submodule ℂ V) : IsCompact (directions N) := by
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  exact (isCompact_sphere 0 1).inter_left Nᗮ.closed_of_finiteDimensional

omit [FiniteDimensional ℂ V] in
theorem direction_not_mem {N : Submodule ℂ V} {v : V} (hv : v ∈ directions N) : v ∉ N := by
  intro h
  have h₀ := inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hv.1 _ h)
  simpa [h₀,Metric.mem_sphere] using hv.2

theorem negative_direction {N : Submodule ℂ V} {B : Module.End ℂ V} (hb : B.IsSymmetric)
    (hn : N ≤ ker B) {x : V} (hx : (⟪B x,x⟫_ℂ).re < 0) :
    ∃ v ∈ directions N, (⟪B v,v⟫_ℂ).re < 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ N ⊔ Nᗮ by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; exact Submodule.mem_top)
  have he : B u = 0 := hn hu
  rw [map_add,he,zero_add,inner_add_right,hb v u,he,inner_zero_right,zero_add] at hx
  have h₀ : v ≠ 0 := by intro h; simp [h] at hx
  have hp : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h₀)
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v,⟨Nᗮ.smul_mem _ hv,?_⟩,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  · rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hp hx)

end Upq.Hermitian
