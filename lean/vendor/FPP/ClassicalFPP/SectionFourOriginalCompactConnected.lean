import ClassicalFPP.SectionFourCompactLeviLevelCoordinates
import ClassicalFPP.SectionFourCompactPointSeparation
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

noncomputable section
open Matrix TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)

theorem generalLinearCoordinate_isDomain : IsDomain (coordinateHopfAlgebra ℂ n) := by
  letI : IsDomain (CoordinateRing ℂ n) :=
    Localization.Away.isDomain (Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ)
  exact Function.Injective.isDomain (coordinateHopfAlgebraAlgEquiv ℂ n).symm
    (coordinateHopfAlgebraAlgEquiv ℂ n).symm.injective

theorem compactOriginalCoordinate_isDomain :
    IsDomain (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) := by
  letI := generalLinearCoordinate_isDomain n
  exact Function.Injective.isDomain (compactGeneralLinearCoordinateEquiv n).symm
    (compactGeneralLinearCoordinateEquiv n).symm.injective

/-- The original ambient complexified compact group is connected,
expressed by the absence of nontrivial coordinate idempotents. -/
theorem compactOriginalCoordinate_connected
    (e : ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  letI := compactOriginalCoordinate_isDomain n
  have hz : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  exact (mul_eq_zero.mp hz).imp_right (fun h ↦ sub_eq_zero.mp h)

variable (c : Fin n → ℝ)

theorem compactLeviLevelCoordinate_finiteType :
    Algebra.FiniteType ℂ (CompactLeviLevelCoordinateAlgebra n c) := by
  infer_instance

theorem compactLeviComplexCoordinate_finiteType :
    Algebra.FiniteType ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) :=
  Algebra.FiniteType.equiv (compactLeviLevelCoordinate_finiteType n c)
    (compactLeviLevelCoordinateEquiv n c).symm

/-- Complex algebraic points separate the full original compact Levi,
including every repeated and zero signed-content level. -/
theorem compactLeviComplexAlgebraicPointsSeparate :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) := by
  let C := CompactLeviLevelCoordinateAlgebra n c
  letI := compactLeviLevelCoordinate_finiteType n c
  have hC : AlgebraicPointsSeparate C :=
    algebraicPointsSeparate_of_reduced_finiteType C
  let e := compactLeviLevelCoordinateEquiv n c
  intro x y h
  apply e.injective
  apply hC
  intro p
  exact h (p.comp e.toAlgHom)

end ClassicalFPP.SectionFour
