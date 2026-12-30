import AlgebraicFPP.Symplectic.RotationEigenPoint
import ClassicalFPP.SectionFourPositiveCompactCompression

noncomputable section
open Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ)
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c
local notation "N" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ

def originalCompactLeviPointUnit (f : B →ₐ[ℂ] ℂ) : Matrix.GeneralLinearGroup (Fin r) ℂ :=
  Matrix.GeneralLinearGroup.map f.toRingHom (compactLeviUniversalGeneralLinear r c)

theorem originalCompactLeviPoint_defining_matrix (f : B →ₐ[ℂ] ℂ) :
    (compactLeviComplexDefiningMatrix r c).map f =
      scalarCompactInverseMatrix (originalCompactLeviPointUnit r c f) := by
  let U := originalCompactLeviPointUnit r c f
  have hu : Commute U.val (Matrix.diagonal (fun i ↦ (c i : ℂ))) := by
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) B ↦ M.map f)
      (compactLeviUniversalGeneralLinear_commute_diagonal r c).eq
    have hd : (Matrix.diagonal (fun i ↦ algebraMap ℝ B (c i))).map f =
        Matrix.diagonal (fun i ↦ (c i : ℂ)) := by
      rw [Matrix.diagonal_map (map_zero f)]
      congr 1
      funext i
      exact (f.restrictScalars ℝ).commutes (c i)
    rw [Matrix.map_mul, Matrix.map_mul, hd] at h
    exact h
  have he : compactLeviComplexCoordinateEval r c U hu = f := compactLeviBlockCoordinate_ext r c ℂ (by
    rw [compactLeviComplexCoordinateEval_upperBlock]
    rfl)
  have ht := compactLeviComplexCoordinateEval_matrix r c U hu
  rw [he] at ht
  exact ht

theorem originalCompactLeviPoint_defining_action (f : B →ₐ[ℂ] ℂ)
    (v : Fin r ⊕ Fin r → ℂ) :
    atPoint f (originalCompactLeviDefiningGKModule r c).coaction v =
      scalarCompactInverseMatrix (originalCompactLeviPointUnit r c f) *ᵥ v := by
  have hm := (originalCompactLeviDefiningGKModule_compact r c f).trans
    (originalCompactLeviPoint_defining_matrix r c f)
  have hl := congrArg (fun M : N ↦ Matrix.toLinAlgEquiv' M) hm
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hl
  exact LinearMap.congr_fun hl v

variable (ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
  (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i)
  (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c))
local notation "E" => originalRotationEigenspaceModule r c hB ((a : ℂ) * Complex.I)
local notation "eig" => originalSignedEigenEquiv r c hB ε hε a ha hc

theorem originalSignedEigenEquiv_compact (f : B →ₐ[ℂ] ℂ) (x : Fin r → ℂ) :
    (eig).symm (atPoint f (E).coaction (eig x)) =
      signedCompactCompression r ε (originalCompactLeviPointUnit r c f) *ᵥ x := by
  have hn := originalRotationEigenspace_point r c hB ((a : ℂ) * Complex.I) f (eig x)
  have h := hn.symm.trans (originalCompactLeviPoint_defining_action r c f
    (signedRotationEigenEmbedding r ε x))
  funext i
  exact (congrFun h (.inl i)).trans
    (scalarCompactInverse_signedEigen_upper r ε (originalCompactLeviPointUnit r c f) x i)

def originalPositiveFactorCompactMatrix (p q : ℕ) (a : ℝ) (ha : 0 < a) :
    Matrix (Fin (p + q)) (Fin (p + q)) (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) :=
  (compactFactorMatrixBlocks p q _).symm
    (Matrix.fromBlocks (compactFactorTopGeneralLinear p q a ha).val 0 0
      ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val.transpose)

theorem originalPositiveFactorCompactMatrix_coordinates (p q : ℕ) (a : ℝ) (ha : 0 < a) :
    originalPositiveFactorCompactMatrix p q a ha =
      (Matrix.fromBlocks
        (fun i j ↦ (originalFoldedUnitaryCompactCoordinates p q a ha).topEntry i j) 0 0
        (fun i j ↦ (originalFoldedUnitaryCompactCoordinates p q a ha).bottomEntry i j)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
  have ht : (fun i j ↦ (originalFoldedUnitaryCompactCoordinates p q a ha).topEntry i j) =
      (compactFactorTopGeneralLinear p q a ha).val :=
    funext (fun i ↦ funext (fun j ↦ originalFoldedUnitaryCompactCoordinates_top p q a ha i j))
  have hb : (fun i j ↦ (originalFoldedUnitaryCompactCoordinates p q a ha).bottomEntry i j) =
      ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val.transpose :=
    funext (fun i ↦ funext (fun j ↦ originalFoldedUnitaryCompactCoordinates_bottom p q a ha i j))
  rw [ht, hb]
  rfl

theorem originalPositiveFactorCompactMatrix_compression (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (f : (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) →ₐ[ℂ] ℂ) :
    signedCompactCompression (p + q) (compactFactorSigns p q)
        (originalCompactLeviPointUnit (p + q) (compactFactorSignedLevel p q a) f) =
      (originalPositiveFactorCompactMatrix p q a ha).map f := by
  let C := ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
  let U := originalCompactLeviPointUnit (p + q) (compactFactorSignedLevel p q a) f
  let T := Matrix.GeneralLinearGroup.map f.toRingHom (compactFactorTopGeneralLinear p q a ha)
  let D := Matrix.GeneralLinearGroup.map f.toRingHom (compactFactorBottomGeneralLinear p q a ha)
  have hu : Units.map (compactFactorMatrixBlocks p q ℂ).toMonoidHom U = compactBlockDiagonalUnit T D := by
    apply Units.ext
    change compactFactorMatrixBlocks p q ℂ
      ((compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val.map f) =
        Matrix.fromBlocks ((compactFactorTopGeneralLinear p q a ha).val.map f) 0 0
          ((compactFactorBottomGeneralLinear p q a ha).val.map f)
    rw [← compactFactorMatrixBlocks_map]
    have h := congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) C ↦ M.map f)
      (compactFactorUniversalBlocks_reassemble p q a ha)
    change (compactFactorMatrixBlocks p q C
      (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val).map f =
        (Matrix.fromBlocks (compactFactorTopGeneralLinear p q a ha).val 0 0
          (compactFactorBottomGeneralLinear p q a ha).val).map f at h
    simpa only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f)] using h
  apply (compactFactorMatrixBlocks p q ℂ).injective
  rw [signedCompactCompression_blocks p q U T D hu, ← compactFactorMatrixBlocks_map]
  change Matrix.fromBlocks T.val 0 0 (D⁻¹).val.transpose =
    ((compactFactorMatrixBlocks p q C)
      ((compactFactorMatrixBlocks p q C).symm
        (Matrix.fromBlocks (compactFactorTopGeneralLinear p q a ha).val 0 0
          ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val.transpose))).map f
  rw [AlgEquiv.apply_symm_apply, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero f)]
  simp only [Matrix.map_zero _ (map_zero f)]
  have hi : (D⁻¹).val = ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val.map f :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin q) ℂ ↦ g.val)
      (map_inv (Matrix.GeneralLinearGroup.map f.toRingHom)
        (compactFactorBottomGeneralLinear p q a ha)).symm
  rw [hi]
  rfl

/-- The full compact action in the original eigenbasis is the folded defining action. -/
theorem originalPositiveFactorDefining_compact_matrix (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (f : (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) →ₐ[ℂ] ℂ) :
    LinearMap.toMatrix (originalPositiveFactorDefiningBasis p q a ha)
      (originalPositiveFactorDefiningBasis p q a ha)
      (atPoint f (originalPositiveFactorDefiningModule p q a ha).coaction) =
        (originalPositiveFactorCompactMatrix p q a ha).map f := by
  apply eigenMatrix_of_equiv_action (p + q) (originalPositiveFactorDefiningEquiv p q a ha)
  intro x
  have h := originalSignedEigenEquiv_compact (p + q) (compactFactorSignedLevel p q a)
    (compactFactorSigns p q) (compactFactorSigns_square p q) a (ne_of_gt ha)
    (compactFactorSignedLevel_eq_mul_sign p q a) (compactFactorAlgebraicPointsSeparate p q a ha) f x
  rw [originalPositiveFactorCompactMatrix_compression p q a ha f] at h
  exact h

end ClassicalFPP.SectionFour
