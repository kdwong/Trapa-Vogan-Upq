import ClassicalFPP.SectionFourOriginalContentProjection
import ClassicalFPP.SectionFourOriginalRealWeights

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
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "𝔱" => originalNativeFullCartan n
local notation "𝔱c" => originalNativeCompactCartan n
local notation "Wc" => Module.Dual ℂ 𝔱c
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- Reality on the imaginary original real compact Cartan, as required
by the original chamber-projection definition. -/
def OriginalCompactWeightIsReal (ν : Wc) : Prop :=
  ∀ T : 𝔱c, ∀ Y : (P).kReal,
    ((T.val : (P).k) : g) = Complex.I ⊗ₜ[ℝ] (Y : g₀) → (ν T).im = 0

private def originalRealCartanAxis (i : Fin n) : (P).kReal :=
  ⟨originalRealCartanRotation n (Pi.single i 1), by
    apply (mem_fixedLieSubalgebra (P).theta _).mpr
    change symplecticNegativeTranspose (originalRealCartanRotation n (Pi.single i 1)) =
      originalRealCartanRotation n (Pi.single i 1)
    exact Subtype.ext (originalRealCartanRotation_skew n (Pi.single i 1))⟩

theorem originalCompactRealWeight_coordinates (ν : Wc) (hν : OriginalCompactWeightIsReal n ν)
    (i : Fin n) : (ψ ν i).im = 0 := by
  have he :
      (((originalNativeCompactCartanBasis n i).val : (P).k) : g) =
        Complex.I ⊗ₜ[ℝ] (originalRealCartanAxis n i : g₀) :=
    originalNativeCompactCartanBasis_original_element n i
  exact hν (originalNativeCompactCartanBasis n i) (originalRealCartanAxis n i) he

/-- Every real original compact weight is represented by real native
coordinates; this covers all competitors in the projection property. -/
theorem originalCompactRealWeight_exists_coordinates (ν : Wc)
    (hν : OriginalCompactWeightIsReal n ν) :
    ∃ v : Fin n → ℝ, originalNativeCompactWeight n (fun i ↦ (v i : ℂ)) = ν := by
  refine ⟨fun i ↦ (ψ ν i).re, ?_⟩
  apply originalNativeCompactWeightCoordinates_injective n
  rw [originalNativeCompactWeight_coordinates]
  ext i
  apply Complex.ext
  · simp
  · simpa using (originalCompactRealWeight_coordinates n ν hν i).symm

theorem originalCompactWeight_real_coordinates (v : Fin n → ℝ) :
    OriginalCompactWeightIsReal n (originalNativeCompactWeight n (fun i ↦ (v i : ℂ))) :=
  originalNativeCompactWeight_real n v

def OriginalLowestCompactDominant (μ : Fin n → ℤ) (hμ : Antitone μ) (ν : Wc) : Prop :=
  OriginalCompactWeightIsReal n ν ∧
    ∀ α : (𝔱).root, (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ originalNativeCompactWeightForm n ν
        (α.1.toLinear.comp (originalNativeCartanEquiv n).toLinearMap)

theorem originalLowestCompactDominant_coordinates_iff (μ : Fin n → ℤ) (hμ : Antitone μ)
    (v : Fin n → ℝ) :
    OriginalLowestCompactDominant n μ hμ (originalNativeCompactWeight n (fun i ↦ (v i : ℂ))) ↔
      Antitone (signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
        (originalLowestPositiveSigns n μ hμ) v) ∧
      ∀ i, 0 ≤ signedRealCoordinateChange (originalLowestAbsoluteOrder n μ hμ)
        (originalLowestPositiveSigns n μ hμ) v i := by
  constructor
  · intro hv
    exact (originalLowestWeightDominant_iff n μ hμ v).mp hv.2
  · intro hv
    exact ⟨originalCompactWeight_real_coordinates n v,
      (originalLowestWeightDominant_iff n μ hμ v).mpr hv⟩

/-- Projection in the actual original compact weight form, with all
real full-dominant original weights allowed as competitors. -/
def OriginalLowestCompactProjection (μ : Fin n → ℤ) (hμ : Antitone μ)
    (ν target : Wc) : Prop :=
  OriginalLowestCompactDominant n μ hμ target ∧
    ∀ η : Wc, OriginalLowestCompactDominant n μ hμ η →
      originalNativeCompactWeightForm n (ν - target) (ν - target) ≤
        originalNativeCompactWeightForm n (ν - η) (ν - η)

theorem originalLowestShiftedMinusRho_eq_real_weight (μ : Fin n → ℤ) (hμ : Antitone μ) :
    originalLowestShiftedMinusRho n μ =
      originalNativeCompactWeight n (fun j ↦
        (((site μ j : ℝ) -
          originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
            (originalLowestPositiveVector_signed_injective μ hμ) j : ℝ) : ℂ)) := by
  apply originalNativeCompactWeightCoordinates_injective n
  exact (originalLowestShiftedMinusRho_coordinates n μ hμ).trans
    (originalNativeCompactWeight_coordinates n (fun j ↦
      (((site μ j : ℝ) -
        originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
          (originalLowestPositiveVector_signed_injective μ hμ) j : ℝ) : ℂ))).symm

/-- The signed-content weight is the actual compact-form projection of
the original shifted weight minus the actual full half-sum. -/
theorem originalLowest_signedContent_weight_projection (μ : Fin n → ℤ) (hμ : Antitone μ) :
    OriginalLowestCompactProjection n μ hμ (originalLowestShiftedMinusRho n μ)
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))) := by
  let u : Fin n → ℝ := fun j ↦ (site μ j : ℝ) -
    originalRegularRhoCoordinates n (originalLowestPositiveVector μ)
      (originalLowestPositiveVector_signed_injective μ hμ) j
  have hν : originalLowestShiftedMinusRho n μ =
      originalNativeCompactWeight n (fun j ↦ (u j : ℂ)) :=
    originalLowestShiftedMinusRho_eq_real_weight n μ hμ
  have hp := originalLowest_signedContent_projection n μ hμ
  refine ⟨(originalLowestCompactDominant_coordinates_iff n μ hμ (signedContent μ)).mpr
    (originalLowestSignedContent_chamber μ hμ), ?_⟩
  intro η hη
  obtain ⟨v, hv⟩ := originalCompactRealWeight_exists_coordinates n η hη.1
  subst η
  have hcone := (originalLowestCompactDominant_coordinates_iff n μ hμ v).mp hη
  have hd := hp.2 v ((originalLowestFullDominant_iff n μ hμ v).mpr hcone)
  have hl : originalNativeCompactWeightForm n
      (originalLowestShiftedMinusRho n μ -
        originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))
      (originalLowestShiftedMinusRho n μ -
        originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))) =
      ∑ i : Fin n, (u i - signedContent μ i) ^ 2 :=
    (congrArg (fun z : Wc ↦ originalNativeCompactWeightForm n
      (z - originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))
      (z - originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))) hν).trans
        (originalNativeCompactWeightForm_sq_dist n u (signedContent μ))
  have hr : originalNativeCompactWeightForm n
      (originalLowestShiftedMinusRho n μ - originalNativeCompactWeight n (fun i ↦ (v i : ℂ)))
      (originalLowestShiftedMinusRho n μ - originalNativeCompactWeight n (fun i ↦ (v i : ℂ))) =
      ∑ i : Fin n, (u i - v i) ^ 2 :=
    (congrArg (fun z : Wc ↦ originalNativeCompactWeightForm n
      (z - originalNativeCompactWeight n (fun i ↦ (v i : ℂ)))
      (z - originalNativeCompactWeight n (fun i ↦ (v i : ℂ)))) hν).trans
        (originalNativeCompactWeightForm_sq_dist n u v)
  exact hl.le.trans (hd.trans hr.symm.le)

/-- Both original real-weight conditions defining lambda_a are proved:
dominance of the actual shifted lowest weight and projection of that
weight minus the actual full half-sum. The original parabolic datum is
not assumed in this statement. -/
theorem originalLowest_lambdaA_weight_conditions (μ : Fin n → ℤ) (hμ : Antitone μ) :
    OriginalLowestCompactDominant n μ hμ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)) +
        (2 : ℕ) • originalNativeCompactRho n) ∧
    OriginalLowestCompactProjection n μ hμ (originalLowestShiftedMinusRho n μ)
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))) := by
  refine ⟨⟨?_, ?_⟩, originalLowest_signedContent_weight_projection n μ hμ⟩
  · exact originalNativeCompact_shifted_weight_real n μ
  · exact originalLowestShiftedWeight_dominant n μ hμ

end ClassicalFPP.SectionFour
