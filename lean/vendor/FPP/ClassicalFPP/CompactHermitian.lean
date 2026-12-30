import SharedGK.Modules.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace ClassicalFPP

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : Representation ℂ K V) (hρ : ∀ v, Continuous fun k ↦ ρ k v)

include hρ in
private theorem compact_inner_integrable (v w : V) :
    Integrable (fun k ↦ inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ w)) (Measure.haar (G := K)) :=
  (((hρ v).comp continuous_inv).inner ((hρ w).comp continuous_inv)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Averaging an auxiliary inner product over a compact group. -/
def averagedHermitianForm : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w ↦ ∫ k, inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ w) ∂Measure.haar)
    (by
      intro v v' w
      simp only [map_add, inner_add_left]
      exact integral_add (compact_inner_integrable ρ hρ v w) (compact_inner_integrable ρ hρ v' w))
    (by
      intro a v w
      simp only [map_smul, inner_smul_left, integral_const_mul, starRingEnd_apply, smul_eq_mul])
    (by
      intro v w w'
      simp only [map_add, inner_add_right]
      exact integral_add (compact_inner_integrable ρ hρ v w) (compact_inner_integrable ρ hρ v w'))
    (by
      intro a v w
      simp only [map_smul, inner_smul_right, integral_const_mul, RingHom.id_apply, smul_eq_mul])

theorem averagedHermitianForm_symm : (averagedHermitianForm ρ hρ).IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  change conj (∫ k, inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ w) ∂Measure.haar) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with k
  exact inner_conj_symm _ _

theorem averagedHermitianForm_invariant (g : K) (v w : V) :
    averagedHermitianForm ρ hρ (ρ g v) (ρ g w) = averagedHermitianForm ρ hρ v w := by
  change (∫ k, inner ℂ (ρ k⁻¹ (ρ g v)) (ρ k⁻¹ (ρ g w)) ∂Measure.haar) =
    ∫ k, inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ w) ∂Measure.haar
  simpa only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] using
    (integral_mul_left_eq_self
      (fun k ↦ inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ w)) g⁻¹ (μ := Measure.haar))

theorem averagedHermitianForm_positive (v : V) (hv : v ≠ 0) :
    0 < (averagedHermitianForm ρ hρ v v).re := by
  change 0 < (∫ k, inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ v) ∂Measure.haar).re
  have hc : Continuous fun k ↦ RCLike.re (inner ℂ (ρ k⁻¹ v) (ρ k⁻¹ v)) :=
    RCLike.continuous_re.comp (((hρ v).comp continuous_inv).inner ((hρ v).comp continuous_inv))
  have hp := integral_pos_of_integrable_nonneg_nonzero (μ := Measure.haar (G := K)) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun k ↦ inner_self_nonneg (𝕜 := ℂ) (x := ρ k⁻¹ v))
    (x := (1 : K)) (by
      simpa only [inv_one, map_one, Module.End.one_apply] using
        ne_of_gt ((re_inner_self_pos (𝕜 := ℂ)).mpr hv))
  rw [integral_re (compact_inner_integrable ρ hρ v v)] at hp
  simpa only [RCLike.re_to_complex] using hp

end ClassicalFPP
