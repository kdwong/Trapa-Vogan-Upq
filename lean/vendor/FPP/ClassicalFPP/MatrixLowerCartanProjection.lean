import ClassicalFPP.MatrixCenterSpan
import ClassicalFPP.MatrixDiagonalRetraction
import ClassicalFPP.SectionFourPBWCenterProjection
import ClassicalFPP.SectionFourMatrixInfinitesimalProjection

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

/-- The lower triangular Cartan projection for the full general linear
Lie algebra, including its one-dimensional centre in positive rank. -/
def lowerCartanProjection :
    Subalgebra.center ℂ (U M) →ₐ[ℂ] U (matrixDiagonalLie n) :=
  (Subalgebra.center ℂ (U (matrixDiagonalLie n))).val.comp
    (pbwCenterProjection (matrixLowerLie n) (matrixDiagonalLie n)
      (matrixUpperStrictLie n) (matrixLowerStrictLie n) (matrix_opposite_triangular_isCompl n).symm
      (lowerDiagonalProjection n) (matrixDiagonal_le_lower n) (matrixLowerStrict_le_lower n)
      (lowerDiagonalProjection_restrict n) (lowerDiagonalProjection_kills n)
      (matrixDiagonal_normalizes_upper n) (matrix_center_mem_diagonal_sup_lower n)).val

theorem lowerCartanProjection_spec :
    IsMatrixLowerCartanProjection n (lowerCartanProjection n) :=
  (pbwCenterProjection (matrixLowerLie n) (matrixDiagonalLie n)
    (matrixUpperStrictLie n) (matrixLowerStrictLie n) (matrix_opposite_triangular_isCompl n).symm
    (lowerDiagonalProjection n) (matrixDiagonal_le_lower n) (matrixLowerStrict_le_lower n)
    (lowerDiagonalProjection_restrict n) (lowerDiagonalProjection_kills n)
    (matrixDiagonal_normalizes_upper n) (matrix_center_mem_diagonal_sup_lower n)).property.2

end ClassicalFPP.SectionFour
