import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalNoncompactRadical
import ClassicalFPP.SectionFourFoldedNilradicalWeights
import ClassicalFPP.SectionSixShift

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem gradingSign_complex (x : ℝ) :
    (gradingSign x : ℂ) =
      (if 0 < x then 1 else 0) - (if x < 0 then 1 else 0) := by
  by_cases hp : 0 < x
  · simp [gradingSign, hp, not_lt_of_ge hp.le]
  · by_cases hn : x < 0 <;> simp [gradingSign, hp, hn]

private theorem card_filter_complex {I : Type*} [Fintype I]
    (p : I → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℂ) = ∑ i, if p i then (1 : ℂ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem symplectic_coefficient_complex {I : Type*} [Fintype I] [DecidableEq I]
    (c : I → ℝ) (i : I) :
    (symplecticRadicalWeightCoefficient c i : ℂ) =
      (((Finset.univ.filter (fun j ↦ 0 < c i + c j)).card : ℂ) +
          if 0 < c i + c i then 1 else 0) -
        (((Finset.univ.filter (fun j ↦ c i + c j < 0)).card : ℂ) +
          if c i + c i < 0 then 1 else 0) := by
  rw [symplecticRadicalWeightCoefficient, Int.cast_add, Int.cast_sum]
  simp_rw [gradingSign_complex]
  rw [Finset.sum_sub_distrib, card_filter_complex, card_filter_complex]
  have hp : 0 < c i + c i ↔ 0 < c i := by constructor <;> intro h <;> linarith
  have hn : c i + c i < 0 ↔ c i < 0 := by constructor <;> intro h <;> linarith
  simp only [hp, hn]
  ring

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => originalNativeSymplecticMatrixCoordinates n
variable (c : Fin n → ℝ)
local notation "N" => originalNoncompactGradedRadical n c
local notation "E" => originalNoncompactRadicalCoordinateEquiv n c
local notation "U" => originalPositiveSymmetricMatrices n c
local notation "D" => originalNegativeSymmetricMatrices n c

/-- The Cartan action in the two original noncompact radical blocks. -/
def originalNoncompactRadicalCartanAction (v : Fin n → ℂ) : Module.End ℂ N :=
  (E).symm.conj
    (LinearMap.prodMap
      (supportedSymmetricCartanAction (fun i j : Fin n ↦ 0 < c i + c j) v)
      (-supportedSymmetricCartanAction (fun i j : Fin n ↦ c i + c j < 0) v))

private theorem original_radical_coordinate_lie (X : N) :
    (C).lie X.val =
      symplecticUpper ⟨((E) X).1.val, ((E) X).1.property.1⟩ +
        symplecticLower ⟨((E) X).2.val, ((E) X).2.property.1⟩ := by
  apply Subtype.ext
  have hx := (C).noncompact_iff X.val |>.mp X.property.2
  change ((C).lie X.val).val =
    Matrix.fromBlocks 0 (((C).lie X.val).val.toBlocks₁₂) 0 0 +
      Matrix.fromBlocks 0 0 (((C).lie X.val).val.toBlocks₂₁) 0
  simp only [Matrix.fromBlocks_add, zero_add, add_zero]
  rw [← Matrix.fromBlocks_toBlocks ((C).lie X.val).val, hx.1, hx.2]
  simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁]

/-- The transported endomorphism is the actual original bracket action. -/
theorem originalNoncompactRadicalCartanAction_bracket (v : Fin n → ℂ) (X : N) :
    (originalNoncompactRadicalCartanAction n c v X).val =
      ⁅((originalNativeFullCartanCoordinates n).symm v).val, X.val⁆ := by
  have he :
      (E) (originalNoncompactRadicalCartanAction n c v X) =
        ((supportedSymmetricCartanAction (fun i j : Fin n ↦ 0 < c i + c j) v) ((E) X).1,
         -(supportedSymmetricCartanAction (fun i j : Fin n ↦ c i + c j < 0) v) ((E) X).2) := by
    change (E) ((E).symm _) = _
    rw [(E).apply_symm_apply]
    rfl
  have hT : (C).lie ((originalNativeFullCartanCoordinates n).symm v).val =
      symplecticLevi (Matrix.diagonal v) := by
    apply Subtype.ext
    rw [originalNativeFullCartan_matrix, (originalNativeFullCartanCoordinates n).apply_symm_apply,
      symplecticLevi_diagonal_matrix]
  apply (C).lie.injective
  change (C).lie (originalNoncompactRadicalCartanAction n c v X).val =
    (C).lie ⁅((originalNativeFullCartanCoordinates n).symm v).val, X.val⁆
  rw [original_radical_coordinate_lie, he, (C).lie.map_lie, hT,
    original_radical_coordinate_lie, lie_add, symplecticUpper_lie, symplecticLower_lie]
  apply Subtype.ext
  ext (i | i) (j | j) <;>
    simp [symplecticUpper, symplecticLower, Matrix.fromBlocks,
      supportedSymmetricCartanAction, symmetricMatrixAction_val,
      dualSymmetricMatrixAction_val, symmetricMatrixAmbientAction, Matrix.diagonal_transpose]

/-- The exact original noncompact determinant differential for every
real grading, including all zero and repeated grades. -/
theorem originalNoncompactRadicalCartanAction_trace (v : Fin n → ℂ) :
    LinearMap.trace ℂ N (originalNoncompactRadicalCartanAction n c v) =
      ∑ i, (symplecticRadicalWeightCoefficient c i : ℂ) * v i := by
  unfold originalNoncompactRadicalCartanAction
  rw [LinearMap.trace_conj', LinearMap.trace_prodMap']
  have hn := (LinearMap.trace ℂ D).map_neg
    (supportedSymmetricCartanAction (fun i j : Fin n ↦ c i + c j < 0) v)
  rw [hn, ← sub_eq_add_neg]
  rw [supportedSymmetricCartanAction_trace _ (fun i j ↦ by simp only [add_comm]),
    supportedSymmetricCartanAction_trace _ (fun i j ↦ by simp only [add_comm])]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul, ← symplectic_coefficient_complex]

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "D₀" => originalNativeCompactWeightData n
local notation "N₀" => originalNoncompactGradedRadical n (signedContent μ)

private def originalContentRadicalCarrierEquiv :
    (Q).noncompactRadicalSubspace ≃ₗ[ℂ] N₀ where
  toFun X := ⟨(X.val : g), X.val.property, X.property⟩
  invFun X := ⟨⟨X.val, X.property.1⟩, X.property.2⟩
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv X := Subtype.ext rfl
  map_add' X Y := Subtype.ext rfl
  map_smul' z X := Subtype.ext rfl

/-- The shift supplied in Theorem 2.3 is computed on the original
Cartan. The signature comparison itself is used as an input. -/
theorem originalContent_noncompactShift
    (C₀ : BottomLayerCartan (D₀) (Q)) (T : (D₀).h) :
    C₀.noncompactShift T =
      ∑ i, (symplecticRadicalWeightCoefficient (signedContent μ) i : ℂ) *
        originalNativeCompactCartanCoordinates n T i := by
  letI := (Q).noncompactRadicalCoaction C₀.ambientPoints C₀.leviPoints
  let A := RationalComodule.lieAction (B := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ))
    (Q).noncompactRadicalSubspace (C₀.tangent T)
  let e₀ := originalContentRadicalCarrierEquiv n μ hμ hc
  let v := originalNativeCompactCartanCoordinates n T
  have hT : ((originalNativeFullCartanCoordinates n).symm v).val =
      ((T.val : (originalSymplecticCartanPair n).k) : g) := by
    change ((originalNativeFullCartanCoordinates n).symm
      (originalNativeCompactCartanCoordinates n T)).val = _
    rw [← originalNativeCartanEquiv_coordinates n T,
      (originalNativeFullCartanCoordinates n).symm_apply_apply]
    rfl
  have hint (M : (Q).noncompactRadicalSubspace) :
      e₀ (A M) = originalNoncompactRadicalCartanAction n (signedContent μ) v (e₀ M) := by
    apply Subtype.ext
    change (((A M : (Q).noncompactRadicalSubspace) : (Q).u) : g) = _
    rw [SectionSix.noncompact_lieAction_bracket, C₀.tangent_eq,
      originalNoncompactRadicalCartanAction_bracket, hT]
    rfl
  have hconj : e₀.conj A = originalNoncompactRadicalCartanAction n (signedContent μ) v := by
    apply LinearMap.ext
    intro M
    change e₀ (A (e₀.symm M)) = _
    simpa only [e₀.apply_symm_apply] using hint (e₀.symm M)
  change LinearMap.trace ℂ (Q).noncompactRadicalSubspace A = _
  rw [← LinearMap.trace_conj' A e₀, hconj, originalNoncompactRadicalCartanAction_trace]

/-- Coordinates of the actual Levi lowest weight supplied by Theorem 2.3. -/
theorem originalSelectedLevi_lowest_coordinates

    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (C₀ : BottomLayerCartan (D₀) (Q)) (lambdaA : C₀.Weight)
    (Z : ABPTV.CorrespondingLeviDatum C₀ X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) lambdaA) :
    originalNativeCompactWeightCoordinates n Z.lowestWeight =
      fun i ↦ (μ i : ℂ) - (symplecticRadicalWeightCoefficient (signedContent μ) i : ℂ) := by
  ext i
  have hcoord :
      originalNativeCompactCartanCoordinates n (originalNativeCompactCartanBasis n i) =
        Pi.single i (1 : ℂ) := by
    change originalNativeCompactCartanCoordinates n
      ((originalNativeCompactCartanCoordinates n).symm ((Pi.basisFun ℂ (Fin n)) i)) = _
    rw [(originalNativeCompactCartanCoordinates n).apply_symm_apply]
    ext j
    simp
  have hshift : C₀.noncompactShift (originalNativeCompactCartanBasis n i) =
      (symplecticRadicalWeightCoefficient (signedContent μ) i : ℂ) := by
    rw [originalContent_noncompactShift, hcoord]
    simp [Pi.single_apply, mul_ite, eq_comm]
  have hweight := congrFun
    (originalNativeCompactWeight_coordinates n (fun j ↦ (μ j : ℂ))) i
  change (originalNativeCompactWeight n (fun j ↦ (μ j : ℂ)))
    (originalNativeCompactCartanBasis n i) = (μ i : ℂ) at hweight
  have hw := LinearMap.congr_fun Z.weight_shift (originalNativeCompactCartanBasis n i)
  change (originalNativeCompactWeight n (fun j ↦ (μ j : ℂ))) (originalNativeCompactCartanBasis n i) =
    Z.lowestWeight (originalNativeCompactCartanBasis n i) +
      C₀.noncompactShift (originalNativeCompactCartanBasis n i) at hw
  change Z.lowestWeight (originalNativeCompactCartanBasis n i) = _
  rw [hweight, hshift] at hw
  exact eq_sub_iff_add_eq.mpr hw.symm

/-- The folded inducing weight is the native lowest weight of the
actual selected Levi representation translated by n+1. -/
theorem originalSelectedLevi_folded_weight_translation

    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (C₀ : BottomLayerCartan (D₀) (Q)) (lambdaA : C₀.Weight)
    (Z : ABPTV.CorrespondingLeviDatum C₀ X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) lambdaA)
    (i : Fin n) (hi : signedContent μ i ≠ 0) :
    (foldedUnitaryLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) μ i : ℂ) =
      (if originalFoldedRow μ i then originalNativeCompactWeightCoordinates n Z.lowestWeight i
        else -originalNativeCompactWeightCoordinates n Z.lowestWeight i) +
          ((n + 1 : ℕ) : ℂ) := by
  rw [originalSelectedLevi_lowest_coordinates n μ hμ hc X C₀ lambdaA Z]
  have ht :
      (foldedUnitaryLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) μ i : ℂ) =
        (nativeLeviWeightCoordinate (originalFoldedRow μ) (signedContent μ) μ i : ℂ) +
          ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast original_folded_levi_weight_translation μ i hi
  by_cases hr : originalFoldedRow μ i = true <;>
    simpa [nativeLeviWeightCoordinate, hr] using ht

end ClassicalFPP.SectionFour
