import ClassicalFPP.OriginalCompactHighestGrading
import ClassicalFPP.SectionFourOriginalTangentIntertwiner
import ClassicalFPP.SectionFourMatrixTensorOccurrence
import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourOriginalPieri

/-! The general matrix tensor occurrence gives occurrence in the actual
original rational compact representation, without a further equivariance
or infinitesimal irreducibility assumption. -/

noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

theorem original_rational_tensor_occurrence_of_matrix (n : ℕ)
    (h : MatrixTensorOccurrenceStatement n) :
    OriginalRationalTensorOccurrenceStatement n := by
  intro δ η W _ _ _ d μ ν hμ hν hδ hη w hw
  have hδirr : MatrixActionIrreducible
      (originalCompactMatrixAction (n + 1) δ.action) :=
    matrixActionIrreducible_of_lie _
      (originalCompactType_matrixLieIrreducible_algebraic n
        (compactCoordinateAlgebraicPointsSeparate (n + 1)) δ
        (compactOriginalCoordinate_connected (n + 1)))
  have hηirr : MatrixActionIrreducible
      (originalCompactMatrixAction (n + 1) η.action) :=
    matrixActionIrreducible_of_lie _
      (originalCompactType_matrixLieIrreducible_algebraic n
        (compactCoordinateAlgebraicPointsSeparate (n + 1)) η
        (compactOriginalCoordinate_connected (n + 1)))
  obtain ⟨f, hf⟩ := h
    (originalCompactMatrixAction (n + 1) δ.action)
    (originalCompactMatrixAction (n + 1) d)
    (originalCompactMatrixAction (n + 1) η.action)
    μ ν hμ hν hδirr hηirr
    (originalCompactType_matrixHighestWeight δ μ hδ)
    (originalCompactType_matrixHighestWeight η ν hη) w hw
  exact ⟨f.original_rational_algebraic δ η d, hf⟩

end ClassicalFPP.SectionFour
