import ClassicalFPP.SectionFourSupportedSymmetricTrace
import ClassicalFPP.SectionFourOriginalContentParabolic

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- The elementary symmetric matrices span the positive noncompact
radical. -/
theorem symmetricRoot_sum {I : Type*} [Fintype I] [DecidableEq I]
    (B : symmetricMatrices I) :
    (1 / 2 : ℂ) • (∑ i, ∑ j, B.val i j • symmetricRoot i j) = B := by
  let f : Matrix I I ℂ →ₗ[ℂ] symmetricMatrices I :=
    matrixSymmetrizer.codRestrict _ matrixSymmetrizer_mem
  have hf : f B.val = B := Subtype.ext (matrixSymmetrizer_of_symmetric B)
  have hu (i j : I) : f (Matrix.single i j 1) = (1 / 2 : ℂ) • symmetricRoot i j := by
    apply Subtype.ext
    change matrixSymmetrizer (Matrix.single i j 1) =
      (1 / 2 : ℂ) • (Matrix.single i j 1 + Matrix.single j i 1)
    simp [matrixSymmetrizer, matrixTranspose, Matrix.transpose_single]
  have hB : (∑ i, ∑ j, B.val i j • Matrix.single i j (1 : ℂ)) = B.val := by
    have hr (i j : I) : (Matrix.stdBasis ℂ I I).repr B.val (i, j) = B.val i j := by
      simp [Matrix.stdBasis]
    simpa only [Fintype.sum_prod_type, hr, Matrix.stdBasis_eq_single] using
      (Matrix.stdBasis ℂ I I).sum_repr B.val
  calc
    _ = ∑ i, ∑ j, B.val i j • ((1 / 2 : ℂ) • symmetricRoot i j) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm _ _ _
    _ = ∑ i, ∑ j, B.val i j • f (Matrix.single i j 1) := by simp only [hu]
    _ = f (∑ i, ∑ j, B.val i j • Matrix.single i j (1 : ℂ)) := by
      simp only [map_sum, map_smul]
    _ = B := by rw [hB, hf]

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => originalNativeSymplecticMatrixCoordinates n
local notation "Idx" => Fin n ⊕ Fin n

variable (c : Fin n → ℝ)

/-- The actual noncompact part of the positive graded radical, viewed
inside the original ambient Lie algebra. -/
def originalNoncompactGradedRadical : Submodule ℂ g :=
  (originalGradedRadical n c).toSubmodule ⊓ (P).p

private theorem grading_matrix_entry (X : g) (i j : Idx) :
    ((C).lie (originalCompactGradingAction n c X)).val i j =
      ((Langlands.signedDiagonalCoordinate c i : ℂ) - (Langlands.signedDiagonalCoordinate c j : ℂ)) *
        ((C).lie X).val i j := by
  have hH : ((C).lie (originalNativeParameterElement n c)).val =
      Matrix.diagonal (fun k : Idx ↦ (Langlands.signedDiagonalCoordinate c k : ℂ)) := by
    rw [originalNativeParameterElement_coordinates]
    ext (i | i) (j | j) <;>
      simp [symplecticLevi, symplecticLeviMatrix, Langlands.signedDiagonalCoordinate,
        Matrix.fromBlocks, Matrix.diagonal_apply]
  change ((C).lie ⁅originalNativeParameterElement n c, X⁆).val i j = _
  rw [(C).lie.map_lie]
  change (((C).lie (originalNativeParameterElement n c)).val * ((C).lie X).val -
    ((C).lie X).val * ((C).lie (originalNativeParameterElement n c)).val) i j = _
  rw [hH, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Strictly positive grading forces precisely the original matrix support. -/
theorem originalGradedRadical_matrix_support {X : g} (hX : X ∈ originalGradedRadical n c) :
    ∀ i j : Idx, ¬ Langlands.signedDiagonalCoordinate c j < Langlands.signedDiagonalCoordinate c i →
      ((C).lie X).val i j = 0 := by
  have hx : X ∈ originalGradingPart n c {z | 0 < z.re} := by
    rw [← originalGradedRadical_eq_gradingPart]
    exact hX
  clear hX
  induction hx using Submodule.iSup_induction' with
  | zero => intro i j _; simp
  | add X Y _ _ hX hY =>
    intro i j hij
    change ((C).lie (X + Y)).val i j = 0
    rw [map_add]
    change ((C).lie X).val i j + ((C).lie Y).val i j = 0
    rw [hX i j hij, hY i j hij, zero_add]
  | mem z X hX =>
    by_cases hz : 0 < z.re
    · have he : X ∈ (originalCompactGradingAction n c).eigenspace z := by
        simpa only [Set.mem_setOf_eq, iSup_pos hz] using hX
      intro i j hij
      by_contra hne
      have hm := congrArg (fun Y : g ↦ ((C).lie Y).val i j)
        (Module.End.mem_eigenspace_iff.mp he)
      rw [grading_matrix_entry, map_smul] at hm
      change (_ - _) * ((C).lie X).val i j = z * ((C).lie X).val i j at hm
      have heq := mul_right_cancel₀ hne hm
      have hr := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.ofReal_re] at hr
      have hle := not_lt.mp hij
      linarith
    · have he : X = 0 := by
        simpa only [Set.mem_setOf_eq, iSup_neg hz, Submodule.mem_bot] using hX
      subst X
      intro i j _
      simp

abbrev originalPositiveSymmetricMatrices :=
  supportedSymmetricMatrices (fun i j : Fin n ↦ 0 < c i + c j)

abbrev originalNegativeSymmetricMatrices :=
  supportedSymmetricMatrices (fun i j : Fin n ↦ c i + c j < 0)

private def originalUpperMap : symmetricMatrices (Fin n) →ₗ[ℂ] g :=
  (C).lie.symm.toLinearMap.comp symplecticUpper

private def originalLowerMap : symmetricMatrices (Fin n) →ₗ[ℂ] g :=
  (C).lie.symm.toLinearMap.comp symplecticLower

private theorem original_upper_root_grading (i j : Fin n) :
    originalCompactGradingAction n c (originalUpperMap n (symmetricRoot i j)) =
      ((c i : ℂ) + (c j : ℂ)) • originalUpperMap n (symmetricRoot i j) := by
  apply (C).lie.injective
  change (C).lie ⁅originalNativeParameterElement n c, (C).lie.symm (symplecticUpper (symmetricRoot i j))⁆ =
    (C).lie (((c i : ℂ) + (c j : ℂ)) • (C).lie.symm (symplecticUpper (symmetricRoot i j)))
  rw [(C).lie.map_lie, originalNativeParameterElement_coordinates, (C).lie.apply_symm_apply,
    map_smul, (C).lie.apply_symm_apply]
  exact symplecticUpper_root_weight _ i j

private theorem original_lower_root_grading (i j : Fin n) :
    originalCompactGradingAction n c (originalLowerMap n (symmetricRoot i j)) =
      (-((c i : ℂ) + (c j : ℂ))) • originalLowerMap n (symmetricRoot i j) := by
  apply (C).lie.injective
  change (C).lie ⁅originalNativeParameterElement n c, (C).lie.symm (symplecticLower (symmetricRoot i j))⁆ =
    (C).lie ((-((c i : ℂ) + (c j : ℂ))) • (C).lie.symm (symplecticLower (symmetricRoot i j)))
  rw [(C).lie.map_lie, originalNativeParameterElement_coordinates, (C).lie.apply_symm_apply,
    map_smul, (C).lie.apply_symm_apply, symplecticLower_lie]
  change symplecticLower (-symmetricMatrixAction (Matrix.diagonal (fun i ↦ (c i : ℂ))).transpose
    (symmetricRoot i j)) = _
  rw [Matrix.diagonal_transpose, symmetricRoot_weight, map_neg, map_smul]
  module

private theorem originalUpper_mem_radical (B : originalPositiveSymmetricMatrices n c) :
    originalUpperMap n ⟨B.val, B.property.1⟩ ∈ originalGradedRadical n c := by
  let B₀ : symmetricMatrices (Fin n) := ⟨B.val, B.property.1⟩
  change originalUpperMap n B₀ ∈ _
  rw [← symmetricRoot_sum B₀]
  simp only [map_smul, map_sum]
  apply (originalGradedRadical n c).smul_mem
  apply (originalGradedRadical n c).sum_mem
  intro i _
  apply (originalGradedRadical n c).sum_mem
  intro j _
  by_cases hij : 0 < c i + c j
  · apply (originalGradedRadical n c).smul_mem
    change originalUpperMap n (symmetricRoot i j) ∈ (originalGradedRadical n c).toSubmodule
    rw [originalGradedRadical_eq_gradingPart]
    apply Submodule.mem_iSup_of_mem ((c i : ℂ) + (c j : ℂ))
    apply Submodule.mem_iSup_of_mem (show 0 < ((c i : ℂ) + (c j : ℂ)).re by simpa using hij)
    exact Module.End.mem_eigenspace_iff.mpr (original_upper_root_grading n c i j)
  · have hz : B₀.val i j = 0 := B.property.2 i j hij
    rw [hz, zero_smul]
    exact (originalGradedRadical n c).zero_mem

private theorem originalLower_mem_radical (B : originalNegativeSymmetricMatrices n c) :
    originalLowerMap n ⟨B.val, B.property.1⟩ ∈ originalGradedRadical n c := by
  let B₀ : symmetricMatrices (Fin n) := ⟨B.val, B.property.1⟩
  change originalLowerMap n B₀ ∈ _
  rw [← symmetricRoot_sum B₀]
  simp only [map_smul, map_sum]
  apply (originalGradedRadical n c).smul_mem
  apply (originalGradedRadical n c).sum_mem
  intro i _
  apply (originalGradedRadical n c).sum_mem
  intro j _
  by_cases hij : c i + c j < 0
  · apply (originalGradedRadical n c).smul_mem
    change originalLowerMap n (symmetricRoot i j) ∈ (originalGradedRadical n c).toSubmodule
    rw [originalGradedRadical_eq_gradingPart]
    apply Submodule.mem_iSup_of_mem (-((c i : ℂ) + (c j : ℂ)))
    apply Submodule.mem_iSup_of_mem (show 0 < (-((c i : ℂ) + (c j : ℂ))).re by simpa using neg_pos.mpr hij)
    exact Module.End.mem_eigenspace_iff.mpr (original_lower_root_grading n c i j)
  · have hz : B₀.val i j = 0 := B.property.2 i j hij
    rw [hz, zero_smul]
    exact (originalGradedRadical n c).zero_mem

/-- The original noncompact radical has exactly its two symmetric
blocks, with the grading inequalities imposed entry by entry. -/
def originalNoncompactRadicalCoordinateMap :
    originalNoncompactGradedRadical n c →ₗ[ℂ]
      (originalPositiveSymmetricMatrices n c × originalNegativeSymmetricMatrices n c) where
  toFun X :=
    (⟨((C).lie X.val).val.toBlocks₁₂, (symplectic_offDiagonal_blocks_symmetric _).1, by
      intro i j hij
      exact originalGradedRadical_matrix_support n c X.property.1 (.inl i) (.inr j)
        (by change ¬ -c j < c i; intro h; exact hij (by linarith))⟩,
     ⟨((C).lie X.val).val.toBlocks₂₁, (symplectic_offDiagonal_blocks_symmetric _).2, by
      intro i j hij
      exact originalGradedRadical_matrix_support n c X.property.1 (.inr i) (.inl j)
        (by change ¬ c j < -c i; intro h; exact hij (by linarith))⟩)
  map_add' X Y := by
    apply Prod.ext
    · apply Subtype.ext
      change ((C).lie (X.val + Y.val)).val.toBlocks₁₂ =
        ((C).lie X.val).val.toBlocks₁₂ + ((C).lie Y.val).val.toBlocks₁₂
      rw [map_add]
      rfl
    · apply Subtype.ext
      change ((C).lie (X.val + Y.val)).val.toBlocks₂₁ =
        ((C).lie X.val).val.toBlocks₂₁ + ((C).lie Y.val).val.toBlocks₂₁
      rw [map_add]
      rfl
  map_smul' z X := by
    apply Prod.ext
    · apply Subtype.ext
      change ((C).lie (z • X.val)).val.toBlocks₁₂ = z • ((C).lie X.val).val.toBlocks₁₂
      rw [map_smul]
      rfl
    · apply Subtype.ext
      change ((C).lie (z • X.val)).val.toBlocks₂₁ = z • ((C).lie X.val).val.toBlocks₂₁
      rw [map_smul]
      rfl

theorem originalNoncompactRadicalCoordinateMap_bijective :
    Function.Bijective (originalNoncompactRadicalCoordinateMap n c) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    apply (C).lie.injective
    apply Subtype.ext
    change ((C).lie X.val).val = ((C).lie Y.val).val
    have hX := (C).noncompact_iff X.val |>.mp X.property.2
    have hY := (C).noncompact_iff Y.val |>.mp Y.property.2
    have ht := congrArg (fun t ↦ t.1.val) h
    have hb := congrArg (fun t ↦ t.2.val) h
    rw [← Matrix.fromBlocks_toBlocks ((C).lie X.val).val,
      ← Matrix.fromBlocks_toBlocks ((C).lie Y.val).val, hX.1, hX.2, hY.1, hY.2]
    exact congrArg₂ (fun A B : Matrix (Fin n) (Fin n) ℂ ↦ Matrix.fromBlocks 0 A B 0) ht hb
  · rintro ⟨B, D⟩
    let B₀ : symmetricMatrices (Fin n) := ⟨B.val, B.property.1⟩
    let D₀ : symmetricMatrices (Fin n) := ⟨D.val, D.property.1⟩
    let X : g := originalUpperMap n B₀ + originalLowerMap n D₀
    have hXu : X ∈ originalGradedRadical n c :=
      (originalGradedRadical n c).add_mem (originalUpper_mem_radical n c B)
        (originalLower_mem_radical n c D)
    have hXp : X ∈ (P).p := by
      rw [(C).noncompact_iff]
      change (C).lie ((C).lie.symm (symplecticUpper B₀) + (C).lie.symm (symplecticLower D₀)) ∈ _
      rw [map_add, (C).lie.apply_symm_apply, (C).lie.apply_symm_apply]
      constructor <;> change (0 : Matrix (Fin n) (Fin n) ℂ) + 0 = 0 <;> simp
    refine ⟨⟨X, hXu, hXp⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change (((C).lie ((C).lie.symm (symplecticUpper B₀) +
        (C).lie.symm (symplecticLower D₀))).val).toBlocks₁₂ = B.val
      rw [map_add, (C).lie.apply_symm_apply, (C).lie.apply_symm_apply]
      change B.val + (0 : Matrix (Fin n) (Fin n) ℂ) = B.val
      exact add_zero _
    · apply Subtype.ext
      change (((C).lie ((C).lie.symm (symplecticUpper B₀) +
        (C).lie.symm (symplecticLower D₀))).val).toBlocks₂₁ = D.val
      rw [map_add, (C).lie.apply_symm_apply, (C).lie.apply_symm_apply]
      change (0 : Matrix (Fin n) (Fin n) ℂ) + D.val = D.val
      exact zero_add _

def originalNoncompactRadicalCoordinateEquiv :
    originalNoncompactGradedRadical n c ≃ₗ[ℂ]
      (originalPositiveSymmetricMatrices n c × originalNegativeSymmetricMatrices n c) :=
  LinearEquiv.ofBijective (originalNoncompactRadicalCoordinateMap n c)
    (originalNoncompactRadicalCoordinateMap_bijective n c)

end ClassicalFPP.SectionFour
