import ClassicalFPP.SectionFourCentralCompactDefining

/-! The actual native matrix differential of the central defining compact representation. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem linear_map_const_matrix_left {I S : Type*} [Fintype I] [DecidableEq I]
    [CommRing S] [Algebra ℂ S] (f : S →ₗ[ℂ] ℂ)
    (C : Matrix I I ℂ) (X : Matrix I I S) :
    (C.map (algebraMap ℂ S) * X).map f = C * X.map f := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem linear_map_const_matrix_right {I S : Type*} [Fintype I] [DecidableEq I]
    [CommRing S] [Algebra ℂ S] (f : S →ₗ[ℂ] ℂ)
    (X : Matrix I I S) (C : Matrix I I ℂ) :
    (X * C.map (algebraMap ℂ S)).map f = X.map f * C := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem linear_map_scalarCayley {I S : Type*} [Fintype I] [LinearOrder I]
    [CommRing S] [Algebra ℂ S] (f : S →ₗ[ℂ] ℂ)
    (X : Matrix (I ⊕ I) (I ⊕ I) S) :
    (scalarSymplecticCayley X).map f =
      symplecticCayleyInverse I * X.map f * symplecticCayleyMatrix I := by
  rw [scalarSymplecticCayley_apply]
  change ((symplecticCayleyInverse I).map (algebraMap ℂ S) * X *
    (symplecticCayleyMatrix I).map (algebraMap ℂ S)).map f = _
  rw [linear_map_const_matrix_right, linear_map_const_matrix_left]

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ)
local notation "P" => originalSymplecticCartanPair n
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "F" => originalNativeCompactLieEquiv n
local notation "E" => (symplecticComplexification (I := Fin n))

/-- The original defining compact representation differentiates to the
literal native general linear matrix action. -/
theorem centralNativeCompactDefining_matrixAction :
    originalCompactMatrixAction n (centralNativeCompactDefining n) =
      (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)).toAlgHom.toLieHom := by
  apply LieHom.ext
  intro Y
  apply LinearMap.ext
  intro v
  let Z := (F).symm Y
  let t := originalCompactTangentEquiv n Z
  let f := tangentFunctional A t
  change LinearMap.tensorComponent f ((centralNativeCompactDefining n).coact v) = Y.toLin' v
  rw [centralNativeCompactDefining_component]
  have hT : (compactComplexDefiningMatrix n).map f = (E ((P).inclusion t)).val := by
    rw [← compactSymplecticDefiningRepresentation_coefficients]
    change rationalDefiningDifferentialMatrix (compactSymplecticDefiningRepresentation n) t = _
    rw [← compactDefiningMatrixLieHom_apply]
    change (compactDefiningSymplecticLieHom n t).val =
      (E ((E).symm (compactDefiningSymplecticLieHom n t))).val
    rw [(E).apply_symm_apply]
  rw [originalCompactTangentEquiv_inclusion] at hT
  have hθ (X : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
      (E (complexificationLieEquiv (P).theta X)).val = -(E X).val.transpose :=
    symplecticComplexification_theta _ (fun _ ↦ rfl) X
  have hC := symplectic_compact_eq_Levi (symplecticCartanLieCoordinates (E) Z.val)
    ((symplecticCartanLieCoordinates_compact (E) hθ Z.val).mp Z.property)
  have hY : -(symplecticOriginalCompactLieEquiv (E) hθ Z).transpose = Y := by
    have h := (F).apply_symm_apply Y
    change symplecticPhaseMatrixLieEquiv (symplecticOriginalCompactLieEquiv (E) hθ Z) = Y at h
    simpa only [symplecticPhaseMatrixLieEquiv_apply] using h
  have hblock : (symplecticCayleyInverse (Fin n) * (E Z.val).val *
      symplecticCayleyMatrix (Fin n)).toBlocks₂₂ = Y := by
    rw [← symplecticCayley_apply]
    change (symplecticCartanLieCoordinates (E) Z.val).val.toBlocks₂₂ = Y
    rw [hC]
    change -(symplecticOriginalCompactLieEquiv (E) hθ Z).transpose = Y
    exact hY
  have hc : (compactUniversalCayleyMatrix n).map f =
      symplecticCayleyInverse (Fin n) * (E Z.val).val * symplecticCayleyMatrix (Fin n) := by
    rw [compactUniversalCayleyMatrix, linear_map_scalarCayley, hT]
  have hh := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ M.toBlocks₂₂) hc
  change ((compactUniversalCayleyMatrix n).toBlocks₂₂).map f = _ at hh
  rw [hblock] at hh
  rw [hh]

end ClassicalFPP.SectionFour
