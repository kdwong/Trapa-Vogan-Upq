import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalCommonTwist
import ClassicalFPP.SectionFourOriginalNoncompactTrace

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "t" => originalNativeCompactCartan n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private theorem basis_parameter (i : Fin n) :
    originalNativeCompactCartanBasis n i =
      originalNativeCompactCartanParameter n (Pi.single i 1) := by
  apply Subtype.ext
  apply (originalNativeCompactLieEquiv n).injective
  have hcast : (fun j : Fin n ↦ ((Pi.single i (1 : ℝ) : Fin n → ℝ) j : ℂ)) =
      Pi.single i (1 : ℂ) := by
    ext j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj, eq_comm]
  exact (originalNativeCompactCartanBasis_matrix n i).trans
    ((originalNativeCompactLieEquiv_parameter n (Pi.single i 1)).trans
      (congrArg Matrix.diagonal hcast)).symm

private theorem determinant_parameter (c v : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (Y : originalRotationLeviLie n c) (hY : Y.val = originalNativeParameterElement n v) :
    (originalContentLeviDeterminantCharacter n c a).differential Y =
      ((n + 1 : ℕ) : ℂ) * ∑ j : ContentLeviLevelAxes n c a, (c j.val / a : ℂ) * (v j.val : ℂ) := by
  rw [originalContentLeviDeterminant_factor_trace n c a ha]
  apply congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z)
  change (∑ j : ContentLeviLevelAxes n c a, originalContentLeviFactorLie n c a ha Y j j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [originalContentLeviFactorLie_entry, hY, originalNativeParameterElement_matrix]
  norm_num [SectionSix.weightedRotation, Matrix.fromBlocks, Matrix.smul_apply,
    Complex.ext_iff] <;> ring

private theorem sum_level_axis (c : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    (∑ j : ContentLeviLevelAxes n c a,
      (c j.val / a : ℂ) * (((Pi.single i (1 : ℝ) : Fin n → ℝ) j.val) : ℂ)) =
        if |c i| = a then (c i / a : ℂ) else 0 := by
  classical
  by_cases hi : |c i| = a
  · rw [if_pos hi]
    let k : ContentLeviLevelAxes n c a := ⟨i, hi⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro j _ hj
      have hji : j.val ≠ i := fun h ↦ hj (Subtype.ext h)
      simp [Pi.single_apply, hji, Ne.symm hji]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j _
    have hji : j.val ≠ i := by
      intro h
      exact hi (h ▸ j.property)
    simp [Pi.single_apply, hji, Ne.symm hji]

private theorem sum_content_levels (μ : Fin n → ℤ) (i : Fin n) :
    (∑ a ∈ originalPositiveContentLevels μ,
      if |signedContent μ i| = a then (signedContent μ i / a : ℂ) else 0) =
        (gradingSign (signedContent μ i) : ℂ) := by
  classical
  by_cases hz : signedContent μ i = 0
  · simp [hz, gradingSign]
  have hm : |signedContent μ i| ∈ originalPositiveContentLevels μ := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, abs_pos.mpr hz⟩
  rw [Finset.sum_eq_single |signedContent μ i|]
  · rw [if_pos rfl]
    by_cases hp : 0 < signedContent μ i
    · simp [abs_of_pos hp, ne_of_gt hp, gradingSign_of_pos hp]
    · have hn : signedContent μ i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      simp [abs_of_neg hn, hz, gradingSign_of_neg hn]
  · intro a _ ha
    exact if_neg (Ne.symm ha)
  · intro h
    exact (h hm).elim

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "χ" => originalCommonDeterminantCharacter n μ

/-- The compact Cartan weight of the actual common determinant character. -/
def originalCommonDeterminantWeight (C : BottomLayerCartan (D) (Q)) : C.Weight :=
  (χ).differential.toLinearMap.comp ((Q).leviPair.inclusion.toLinearMap.comp C.tangent)

/-- On every original axis the actual determinant twist adds precisely
$(n+1)\operatorname{sgn}(c_i)$, with zero contribution at zero content. -/
theorem originalCommonDeterminantWeight_coordinates (C : BottomLayerCartan (D) (Q))
    (i : Fin n) :
    originalNativeCompactWeightCoordinates n
      (originalCommonDeterminantWeight n μ hμ hc C) i =
        ((n + 1 : ℕ) : ℂ) * (gradingSign (signedContent μ i) : ℂ) := by
  classical
  let Y : originalRotationLeviLie n (signedContent μ) :=
    (Q).leviPair.inclusion (C.tangent (originalNativeCompactCartanBasis n i))
  have hY : (Y : g) = originalNativeParameterElement n (Pi.single i 1) :=
    (C.tangent_eq _).trans
      (congrArg (fun T : t ↦ ((T.val : (P).k) : g)) (basis_parameter n i))
  change (χ).differential Y = _
  change (∑ a ∈ originalPositiveContentLevels μ,
    (originalContentLeviDeterminantCharacter n (signedContent μ) a).differential.toLinearMap) Y = _
  rw [LinearMap.sum_apply]
  calc
    _ = ∑ a ∈ originalPositiveContentLevels μ,
        ((n + 1 : ℕ) : ℂ) *
          (if |signedContent μ i| = a then (signedContent μ i / a : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      change (originalContentLeviDeterminantCharacter n (signedContent μ) a).differential Y = _
      exact (determinant_parameter n (signedContent μ) (Pi.single i 1) a
        (Finset.mem_filter.mp ha).2 Y hY).trans
          (congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z)
            (sum_level_axis n (signedContent μ) a i))
    _ = ((n + 1 : ℕ) : ℂ) * (gradingSign (signedContent μ i) : ℂ) := by
      rw [← Finset.mul_sum, sum_content_levels]

/-- The compact Cartan weight after the actual common determinant twist
is exactly the folded inducing weight on every positive-content axis. -/
theorem originalSelectedLevi_twisted_folded_coordinates

    (X : HC.{0} (splitSymplecticPresentation n).pair) (C : BottomLayerCartan (D) (Q)) (lambdaA : C.Weight)
    (Z : ABPTV.CorrespondingLeviDatum C X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) lambdaA)
    (i : Fin n) (hi : signedContent μ i ≠ 0) :
    (if originalFoldedRow μ i then
      originalNativeCompactWeightCoordinates n
        (Z.lowestWeight + originalCommonDeterminantWeight n μ hμ hc C) i
    else -originalNativeCompactWeightCoordinates n
        (Z.lowestWeight + originalCommonDeterminantWeight n μ hμ hc C) i) =
      (foldedUnitaryLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) μ i : ℂ) := by
  rw [originalSelectedLevi_folded_weight_translation n μ hμ hc X C lambdaA Z i hi]
  have hw := originalCommonDeterminantWeight_coordinates n μ hμ hc C i
  have hadd : originalNativeCompactWeightCoordinates n
      (Z.lowestWeight + originalCommonDeterminantWeight n μ hμ hc C) i =
        originalNativeCompactWeightCoordinates n Z.lowestWeight i +
          ((n + 1 : ℕ) : ℂ) * (gradingSign (signedContent μ i) : ℂ) := by
    rw [map_add]
    exact congrArg (fun z : ℂ ↦ originalNativeCompactWeightCoordinates n Z.lowestWeight i + z) hw
  rw [hadd]
  by_cases hr : originalFoldedRow μ i = true
  ·
    have hp : 0 < signedContent μ i :=
      lt_of_le_of_ne (signedContent_originalFoldedRow_nonneg μ i hr) (Ne.symm hi)
    simp only [hr, ↓reduceIte, gradingSign_of_pos hp, Int.cast_one, mul_one]
  · have hf : originalFoldedRow μ i = false := Bool.eq_false_iff.mpr hr
    have hn : signedContent μ i < 0 :=
      lt_of_le_of_ne (signedContent_originalFoldedRow_nonpos μ i hf) hi
    simp only [hf, Bool.false_eq_true, ↓reduceIte, gradingSign_of_neg hn,
      Int.cast_neg, Int.cast_one, mul_neg_one]
    ring

end ClassicalFPP.SectionFour
