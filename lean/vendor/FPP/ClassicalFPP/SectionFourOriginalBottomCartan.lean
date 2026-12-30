import ClassicalFPP.SectionFourOriginalInvariantForm
import ClassicalFPP.SectionFourOriginalCartanTangent
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourOriginalCompactRealConjugation

noncomputable section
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
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "E" => originalNativeCartanEquiv n

/-- The actual original Cartan, tangent map, positive systems and invariant form
required to apply the supplied Theorem 2.3 to the signed-content parabolic. -/
def originalContentBottomLayerCartan : BottomLayerCartan (D) (Q) := by
  have hn : Nonempty (Fin n) := by
    by_contra hn
    apply hc
    funext i
    exact (hn ⟨i⟩).elim
  let i₀ := Classical.choice hn
  exact
    { ambientPoints := compactCoordinateAlgebraicPointsSeparate n
      leviPoints := compactLeviComplexAlgebraicPointsSeparate n (signedContent μ)
      ambientConnected := compactOriginalCoordinate_connected n
      leviConnected := compactLeviComplexCoordinate_connected n (signedContent μ)
      realAdjoint := originalSymplecticCartanPair_real n
      includeCompact := (E).toLinearMap
      include_eq := originalNativeCartanEquiv_include n
      projectCompact := (E).symm.toLinearMap
      project_eq := originalNativeCartanEquiv_project_eq n
      tangent := originalContentCartanTangent n μ hμ hc
      tangent_eq := originalContentCartanTangent_eq n μ hμ hc
      compactGrading := originalNativeCompactCartanParameter n (signedContent μ)
      grading_eq := originalNativeCartanEquiv_parameter n (signedContent μ)
      positiveElement := originalNativeCompactCartanParameter n (originalLowestPositiveVector μ)
      regular := fun α _ ↦ by
        change (α.1 ((E) (originalNativeCompactCartanParameter n
          (originalLowestPositiveVector μ)))).re ≠ 0
        rw [originalNativeCartanEquiv_parameter]
        exact (originalLowestPositiveCartan n μ hμ).regular α
      positive_full := fun α _ ↦ by
        change (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α ↔
          0 < (α.1 ((E) (originalNativeCompactCartanParameter n
            (originalLowestPositiveVector μ)))).re
        rw [originalNativeCartanEquiv_parameter]
        exact (originalLowestPositiveCartan n μ hμ).rootBase_isPos_iff α
      positive_compact := originalLowestPositiveCartan_compact_positivity n μ hμ
      form := originalNativeFullInvariantForm n i₀
      form_agrees := originalNativeFullInvariantForm_agrees n i₀ }

end ClassicalFPP.SectionFour
