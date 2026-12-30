import ClassicalFPP.MatrixLowerParabolic

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ

theorem matrixLower_mul_diagonal (X Y : matrixLowerLie n) (i : Fin n) :
    (X.val * Y.val) i i = X.val i i * Y.val i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [(matrixLowerLie_mem_iff n _).mp Y.property j i h,mul_zero]
    · rw [(matrixLowerLie_mem_iff n _).mp X.property i j h,zero_mul]
  · simp

/-- Projection of the lower triangular Lie algebra onto its diagonal. -/
def lowerDiagonalProjection : matrixLowerLie n →ₗ⁅ℂ⁆ matrixDiagonalLie n where
  toFun X := matrixDiagonalParameter n X.val.diag
  map_add' X Y := by
    apply Subtype.ext
    change Matrix.diagonal (X.val + Y.val).diag =
      Matrix.diagonal X.val.diag + Matrix.diagonal Y.val.diag
    simp
  map_smul' c X := by
    apply Subtype.ext
    change Matrix.diagonal (c • X.val).diag = c • Matrix.diagonal X.val.diag
    simp
  map_lie' := by
    intro X Y
    apply Subtype.ext
    change Matrix.diagonal (X.val * Y.val - Y.val * X.val).diag =
      ⁅Matrix.diagonal X.val.diag,Matrix.diagonal Y.val.diag⁆
    rw [matrix_lie_eq_zero_of_isDiag (Matrix.isDiag_diagonal _) (Matrix.isDiag_diagonal _)]
    have h : (X.val * Y.val - Y.val * X.val).diag = 0 := by
      funext i
      change (X.val * Y.val) i i - (Y.val * X.val) i i = 0
      rw [matrixLower_mul_diagonal,matrixLower_mul_diagonal,mul_comm,sub_self]
    rw [h]
    exact Matrix.diagonal_zero

theorem lowerDiagonalProjection_restrict (X : matrixDiagonalLie n) :
    lowerDiagonalProjection n (LieSubalgebra.inclusion (matrixDiagonal_le_lower n) X) = X :=
  Subtype.ext X.property.diagonal_diag

theorem lowerDiagonalProjection_kills (X : matrixLowerStrictLie n) :
    lowerDiagonalProjection n (LieSubalgebra.inclusion (matrixLowerStrict_le_lower n) X) = 0 := by
  apply Subtype.ext
  change Matrix.diagonal X.val.diag = 0
  rw [show X.val.diag = 0 from funext fun i ↦ X.property i i le_rfl]
  exact Matrix.diagonal_zero

end ClassicalFPP.SectionFour
