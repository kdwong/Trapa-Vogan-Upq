import ClassicalFPP.SectionFourOriginalNativeCompact
import ClassicalFPP.SectionFourOriginalNativeDefining
import ClassicalFPP.PointRepresentation

noncomputable section
open Matrix WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private theorem inverse_point_matrix {A V ι : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    (c : TauCeti.Comodule ℂ A V) (b : Module.Basis ι ℂ V)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (U : Matrix.GeneralLinearGroup ι ℂ)
    (hk : LinearMap.toMatrix b b (atPoint k.ofConv c) = U.val) :
    LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv c) = (U⁻¹).val := by
  have he : (atPoint (k⁻¹).ofConv c) * (atPoint k.ofConv c) = 1 := by
    apply LinearMap.ext
    intro v
    change atPoint (k⁻¹).ofConv c (atPoint k.ofConv c v) = v
    rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne]
  have hm : LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv c) * U.val = 1 := by
    rw [← hk, ← LinearMap.toMatrix_mul, he, LinearMap.toMatrix_one]
  calc
    _ = LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv c) * (U.val * (U⁻¹).val) := by
      rw [U.mul_inv, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hm, Matrix.one_mul]

private theorem block_contragredient (p q : ℕ) {S : Type*} [CommRing S]
    (A : Matrix.GeneralLinearGroup (Fin p) S) (D : Matrix.GeneralLinearGroup (Fin q) S) :
    compactContragredientUnit (compactFactorBlockUnit p q A (compactContragredientUnit D)) =
      compactFactorBlockUnit p q (compactContragredientUnit A) D := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [compactContragredientUnit, compactFactorBlockUnit, compactFactorMatrixBlocks,
      compactBlockDiagonalUnit, Matrix.reindex, Matrix.fromBlocks]

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "E" => originalPositiveFactorDefiningModule p q a ha
local notation "b" => originalPositiveFactorDefiningBasis p q a ha
local notation "F" => originalNativePositiveDefiningModule p q a ha
local notation "f" => originalNativePositiveDefiningBasis p q a ha
local notation "C" => originalNativeUnitaryCompactCoordinates p q a ha

private def auxiliaryCompactUnit : Matrix.GeneralLinearGroup (Fin (p + q)) B :=
  compactFactorBlockUnit p q (compactFactorTopGeneralLinear p q a ha)
    (compactContragredientUnit (compactFactorBottomGeneralLinear p q a ha))

def originalNativeCompactUnit : Matrix.GeneralLinearGroup (Fin (p + q)) B :=
  compactFactorBlockUnit p q (compactContragredientUnit (compactFactorTopGeneralLinear p q a ha))
    (compactFactorBottomGeneralLinear p q a ha)

theorem originalNativeCompactUnit_contragredient :
    originalNativeCompactUnit p q a ha = compactContragredientUnit (auxiliaryCompactUnit p q a ha) :=
  (block_contragredient p q _ _).symm

theorem originalNativeCompactUnit_coordinates :
    (originalNativeCompactUnit p q a ha).val =
      (Matrix.fromBlocks (fun i j ↦ (C).topEntry i j) 0 0
        (fun i j ↦ (C).bottomEntry i j)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  have ht : (fun i j ↦ (C).topEntry i j) =
      ((compactFactorTopGeneralLinear p q a ha)⁻¹).val.transpose :=
    funext (fun i ↦ funext (fun j ↦ originalNativeUnitaryCompactCoordinates_top p q a ha i j))
  have hb : (fun i j ↦ (C).bottomEntry i j) = (compactFactorBottomGeneralLinear p q a ha).val :=
    funext (fun i ↦ funext (fun j ↦ originalNativeUnitaryCompactCoordinates_bottom p q a ha i j))
  rw [ht, hb]
  rfl

theorem originalNativeDefining_compact_coordinates (k : WithConv (B →ₐ[ℂ] ℂ)) :
    LinearMap.toMatrix (f) (f) (atPoint k.ofConv (F).coaction) =
      (originalNativeCompactUnit p q a ha).val.map k.ofConv := by
  let U := auxiliaryCompactUnit p q a ha
  let Uk := Matrix.GeneralLinearGroup.map k.ofConv.toRingHom U
  have hp : LinearMap.toMatrix (b) (b) (atPoint k.ofConv (E).coaction) = Uk.val :=
    originalPositiveFactorDefining_compact_matrix p q a ha k.ofConv
  have hi : (originalPositiveFactorCompactMatrix p q a ha).map (k⁻¹).ofConv = (Uk⁻¹).val :=
    (originalPositiveFactorDefining_compact_matrix p q a ha (k⁻¹).ofConv).symm.trans
      (inverse_point_matrix (E).coaction (b) k Uk hp)
  have hc := congrArg (fun V : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ ↦ V.val)
    (compactContragredientUnit_map k.ofConv.toRingHom U)
  have hn := congrArg (fun V : Matrix.GeneralLinearGroup (Fin (p + q)) B ↦ V.val.map k.ofConv)
    (originalNativeCompactUnit_contragredient p q a ha)
  exact (originalNativePositiveDefining_compact_matrix p q a ha k).trans
    ((congrArg Matrix.transpose hi).trans (hc.trans hn.symm))

theorem originalNativeCompactUnit_points (k : WithConv (B →ₐ[ℂ] ℂ)) :
    (originalNativeCompactUnit p q a ha).val.map k.ofConv =
      unitaryBlockDiagonal ((C).points k).1.val ((C).points k).2.val := by
  rw [originalNativeCompactUnit_coordinates]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [Matrix.map_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        unitaryBlockDiagonal, Matrix.fromBlocks, UnitaryCompactCoordinates.topEntry]
        using ((C).topEvaluation k i j).symm
    | inr j =>
      simp [Matrix.map_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        unitaryBlockDiagonal, Matrix.fromBlocks, Matrix.zero_apply, map_zero]
  | inr i =>
    cases j with
    | inl j =>
      simp [Matrix.map_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        unitaryBlockDiagonal, Matrix.fromBlocks, Matrix.zero_apply, map_zero]
    | inr j =>
      simpa [Matrix.map_apply, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply,
        unitaryBlockDiagonal, Matrix.fromBlocks, UnitaryCompactCoordinates.bottomEntry]
        using ((C).bottomEvaluation k i j).symm

end ClassicalFPP.SectionFour
