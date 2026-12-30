import ClassicalFPP.SectionFourOriginalWeightProjection

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "Wc" => Module.Dual ℂ (originalNativeCompactCartan n)

theorem originalFullDominant_midpoint (b u v : Fin n → ℝ)
    (hu : OriginalFullDominant n b u) (hv : OriginalFullDominant n b v) :
    OriginalFullDominant n b (fun i ↦ (u i + v i) / 2) := by
  have hH : originalNativeFullCartanParameter n (fun i ↦ (u i + v i) / 2) =
      (1 / 2 : ℂ) • (originalNativeFullCartanParameter n u + originalNativeFullCartanParameter n v) := by
    apply (originalNativeFullCartanCoordinates n).injective
    rw [map_smul, map_add, originalNativeFullCartanCoordinates_parameter,
      originalNativeFullCartanCoordinates_parameter, originalNativeFullCartanCoordinates_parameter]
    ext i
    simp [smul_eq_mul]
    ring
  intro α hp
  have hαu := hu α hp
  have hαv := hv α hp
  change 0 ≤ ((α.1.toLinear : W)
    (originalNativeFullCartanParameter n (fun i ↦ (u i + v i) / 2))).re
  rw [hH, map_smul, map_add]
  norm_num [smul_eq_mul, Complex.mul_re, Complex.add_re] <;> linarith

/-- Uniqueness follows for the actual root-defined cone, including
gradings with zero root values. -/
theorem originalFullProjection_unique (b ν u v : Fin n → ℝ)
    (hu : OriginalFullProjection n b ν u) (hv : OriginalFullProjection n b ν v) : u = v := by
  let m := fun i ↦ (u i + v i) / 2
  have hm : OriginalFullDominant n b m := originalFullDominant_midpoint n b u v hu.1 hv.1
  have hum := hu.2 m hm
  have huv := hu.2 v hv.1
  have hvu := hv.2 u hu.1
  have hquad :
      4 * (∑ i : Fin n, (ν i - m i) ^ 2) =
      2 * (∑ i : Fin n, (ν i - u i) ^ 2) +
        2 * (∑ i : Fin n, (ν i - v i) ^ 2) - ∑ i : Fin n, (u i - v i) ^ 2 := by
    calc
      _ = ∑ i : Fin n, 4 * (ν i - m i) ^ 2 := by rw [Finset.mul_sum]
      _ = ∑ i : Fin n,
          (2 * (ν i - u i) ^ 2 + 2 * (ν i - v i) ^ 2 - (u i - v i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [m]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hz : (∑ i : Fin n, (u i - v i) ^ 2) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (u i - v i))).mp hz
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hp i (Finset.mem_univ i)))

/-- Every actual real compact-weight projection of the original shifted
weight minus full rho is the signed-content weight. -/
theorem originalLowest_signedContent_weight_projection_unique (μ : Fin n → ℤ) (hμ : Antitone μ)
    (η : Wc) (hη : OriginalLowestCompactProjection n μ hμ (originalLowestShiftedMinusRho n μ) η) :
    η = originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)) := by
  let u : Fin n → ℝ := fun j ↦ (site μ j : ℝ) -
    originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
      (originalLowestPositiveVector_signed_injective μ hμ) j
  have hν : originalLowestShiftedMinusRho n μ =
      originalNativeCompactWeight n (fun j ↦ (u j : ℂ)) :=
    originalLowestShiftedMinusRho_eq_real_weight n μ hμ
  obtain ⟨v, hv⟩ := originalCompactRealWeight_exists_coordinates n η hη.1.1
  have hdη : OriginalLowestCompactDominant n μ hμ
      (originalNativeCompactWeight n (fun i ↦ (v i : ℂ))) :=
    hv.symm ▸ hη.1
  have hvproj : OriginalFullProjection n (originalLowestPositiveVector μ) u v := by
    refine ⟨(originalLowestFullDominant_iff n μ hμ v).mpr
      ((originalLowestCompactDominant_coordinates_iff n μ hμ v).mp hdη), ?_⟩
    intro w hw
    have hdw : OriginalLowestCompactDominant n μ hμ
        (originalNativeCompactWeight n (fun i ↦ (w i : ℂ))) :=
      (originalLowestCompactDominant_coordinates_iff n μ hμ w).mpr
        ((originalLowestFullDominant_iff n μ hμ w).mp hw)
    have hc := hη.2 (originalNativeCompactWeight n (fun i ↦ (w i : ℂ))) hdw
    have hl : originalNativeCompactWeightForm n
        (originalLowestShiftedMinusRho n μ - η) (originalLowestShiftedMinusRho n μ - η) =
        ∑ i : Fin n, (u i - v i) ^ 2 :=
      (congrArg₂ (fun (z t : Wc) ↦ originalNativeCompactWeightForm n (z - t) (z - t))
        hν hv.symm).trans (originalNativeCompactWeightForm_sq_dist n u v)
    have hr : originalNativeCompactWeightForm n
        (originalLowestShiftedMinusRho n μ - originalNativeCompactWeight n (fun i ↦ (w i : ℂ)))
        (originalLowestShiftedMinusRho n μ - originalNativeCompactWeight n (fun i ↦ (w i : ℂ))) =
        ∑ i : Fin n, (u i - w i) ^ 2 :=
      (congrArg (fun z : Wc ↦ originalNativeCompactWeightForm n
        (z - originalNativeCompactWeight n (fun i ↦ (w i : ℂ)))
        (z - originalNativeCompactWeight n (fun i ↦ (w i : ℂ)))) hν).trans
          (originalNativeCompactWeightForm_sq_dist n u w)
    exact hl.symm.le.trans (hc.trans hr.le)
  have he : v = signedContent μ := originalFullProjection_unique n
    (originalLowestPositiveVector μ) u v (signedContent μ) hvproj
      (originalLowest_signedContent_projection n μ hμ)
  exact hv.symm.trans
    (congrArg (fun x : Fin n → ℝ ↦ originalNativeCompactWeight n (fun i ↦ (x i : ℂ))) he)

theorem originalLowest_signedContent_weight_projection_iff (μ : Fin n → ℤ) (hμ : Antitone μ)
    (η : Wc) :
    OriginalLowestCompactProjection n μ hμ (originalLowestShiftedMinusRho n μ) η ↔
      η = originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)) := by
  constructor
  · exact originalLowest_signedContent_weight_projection_unique n μ hμ η
  · rintro rfl
    exact originalLowest_signedContent_weight_projection n μ hμ

end ClassicalFPP.SectionFour
