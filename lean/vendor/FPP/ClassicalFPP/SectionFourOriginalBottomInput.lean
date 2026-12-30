import ClassicalFPP.CartanRootHalfSum
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalBottomCartan
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.BottomLayerApplications

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "C" => originalContentBottomLayerCartan n μ hμ hc
local notation "E" => originalNativeCartanEquiv n
local notation "ω" => originalNativeCompactWeight n
local notation "W" => Module.Dual ℂ (originalNativeCompactCartan n)

theorem originalContentBottomCartan_rho :
    (C).rho (fun _ ↦ True) = originalFullWeightRestriction n
      (originalNativeFullRho n (originalLowestPositiveVector μ)) := by
  have hf : Finset.univ.filter (originalLowestPositiveCartan n μ hμ).rootBase.IsPos =
      Finset.univ.filter (fun α : (originalNativeFullCartan n).root ↦
        0 < (α.1 (originalNativeFullCartanParameter n (originalLowestPositiveVector μ))).re) := by
    apply Finset.filter_congr
    intro α _
    exact (originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α
  have hr : SectionSix.cartanRootHalfSum (originalNativeFullCartan n)
      (originalLowestPositiveCartan n μ hμ).rootBase.IsPos =
        originalNativeFullRho n (originalLowestPositiveVector μ) :=
    congrArg (fun s : Finset (originalNativeFullCartan n).root ↦
      (1 / 2 : ℂ) • ∑ α ∈ s, α.1.toLinear) hf
  exact (SectionSix.bottomLayer_rho_all_eq_full_restriction (C)).trans
    (congrArg (fun ν : Module.Dual ℂ (originalNativeFullCartan n) ↦
      ν.comp (E).toLinearMap) hr)

theorem originalContentBottomCartan_dominant_iff (ν : W) :
    (C).Dominant (fun _ ↦ True) ν ↔ OriginalLowestCompactDominant n μ hμ ν := by
  constructor
  · intro h
    exact ⟨h.1, fun α hα ↦ h.2 α trivial hα⟩
  · intro h
    exact ⟨h.1, fun α _ hα ↦ h.2 α hα⟩

theorem originalContentBottomCartan_projection_iff (ν η : W) :
    (C).IsProjection (fun _ ↦ True) ν η ↔ OriginalLowestCompactProjection n μ hμ ν η := by
  constructor
  · rintro ⟨hη, hmin⟩
    exact ⟨(originalContentBottomCartan_dominant_iff n μ hμ hc η).mp hη,
      fun ζ hζ ↦ hmin ζ ((originalContentBottomCartan_dominant_iff n μ hμ hc ζ).mpr hζ)⟩
  · rintro ⟨hη, hmin⟩
    exact ⟨(originalContentBottomCartan_dominant_iff n μ hμ hc η).mpr hη,
      fun ζ hζ ↦ hmin ζ ((originalContentBottomCartan_dominant_iff n μ hμ hc ζ).mp hζ)⟩

/-- The signed-content weight is the actual lambda_a parameter in Theorem 2.3. -/
theorem originalContentBottomCartan_isLambdaA :
    (C).IsLambdaA (ω (fun i ↦ (μ i : ℂ))) (ω (fun i ↦ (signedContent μ i : ℂ))) := by
  have h := originalLowest_lambdaA_weight_conditions n μ hμ
  refine ⟨(originalContentBottomCartan_dominant_iff n μ hμ hc _).mpr h.1, ?_⟩
  apply (originalContentBottomCartan_projection_iff n μ hμ hc _ _).mpr
  let ρ : W := (C).rho (fun _ ↦ True)
  have hρ : ρ = originalFullWeightRestriction n
      (originalNativeFullRho n (originalLowestPositiveVector μ)) :=
    originalContentBottomCartan_rho n μ hμ hc
  have he : ω (fun i ↦ (μ i : ℂ)) + 2 • ((D).rho : W) - ρ =
      originalLowestShiftedMinusRho n μ :=
    congrArg (fun z : W ↦ ω (fun i ↦ (μ i : ℂ)) + 2 • ((D).rho : W) - z)
      hρ
  exact he.symm ▸ h.2

theorem originalContentBottomCartan_contains :
    (C).ContainsLambdaAParabolic (ω (fun i ↦ (signedContent μ i : ℂ))) := by
  intro α hα
  exact (originalNativeCompactWeightForm_full_root n (signedContent μ) α) ▸ hα

/-- The hypotheses of 2.3 for an actual original lowest compact type. -/
def originalContentBottomLayerInput
    (X : HC.{0} (splitSymplecticPresentation n).pair) (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hlow : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hδ : (D).IsHighestWeight δ (ω (fun i ↦ (μ i : ℂ)))) : ABPTV.BottomLayerInput (C) X where
  lowestType := δ
  weight := ω (fun i ↦ (μ i : ℂ))
  lambdaA := ω (fun i ↦ (signedContent μ i : ℂ))
  irreducible := hX
  lowest := hlow
  highest := hδ
  dominant := originalCompactDominant_of_antitone n μ hμ hc (C) μ hμ
  projection := originalContentBottomCartan_isLambdaA n μ hμ hc
  contains := originalContentBottomCartan_contains n μ hμ hc

end ClassicalFPP.SectionFour
