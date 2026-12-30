import ClassicalFPP.SectionFourCompactCoordinateEquivalence
import ClassicalFPP.SectionFourCompactHopfEquivalence
import ClassicalFPP.RationalPointSeparation
import Mathlib.RingTheory.LocalProperties.Reduced

/-! Complex algebraic points separate the complete compact coordinate algebra. -/

noncomputable section
open TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

variable (r : ℕ)

theorem compactGeneralLinearHopfEquiv_matrix :
    (genericMatrix ℂ r).map (compactGeneralLinearHopfEquiv r) =
      (compactUniversalGeneralLinear r).val :=
  compactGeneralLinearCoordinateHom_matrix r

theorem generalLinearAlgebraicPointsSeparate :
    AlgebraicPointsSeparate (coordinateHopfAlgebra ℂ r) := by
  letI : IsReduced (coordinateHopfAlgebra ℂ r) :=
    isReduced_of_injective (coordinateHopfAlgebraAlgEquiv ℂ r).symm
      (coordinateHopfAlgebraAlgEquiv ℂ r).symm.injective
  exact algebraicPointsSeparate_of_reduced_finiteType _

theorem compactCoordinateAlgebraicPointsSeparate :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) := by
  let e := compactGeneralLinearCoordinateEquiv r
  intro a b h
  apply e.symm.injective
  apply generalLinearAlgebraicPointsSeparate r
  intro p
  exact h (p.comp e.symm.toAlgHom)

end ClassicalFPP.SectionFour
