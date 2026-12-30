import SharedGK.Modules.Basic
import ClassicalFPP.CompactHeckeIntegral
import ClassicalFPP.CompactCoalgebraDecomposition

noncomputable section

open WithConv ClassicalFPP.RationalComodule
namespace ClassicalFPP.CompactHecke

universe u
variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]

/-- Projection to the trivial coalgebra summand gives a normalized
left integral on a linearly reductive compact coordinate algebra. -/
def normalizedLeftIntegral (sep : AlgebraicPointsSeparate B)
    (red : IsLinearlyReductive.{u} B) :
    {y : WithConv (B →ₗ[ℂ] ℂ) // IsLeftIntegral y ∧ y 1 = 1} := by
  let D := Classical.choice (nonempty_finiteCoalgebraDecomposition sep red)
  let _ := D.decidable
  exact ⟨(localUnit D.summand D.internal {D.trivial}).val,
    integralAtTrivial_left D.summand D.internal D.trivial D.trivial_eq,
    integralAtTrivial_one D.summand D.internal D.trivial D.trivial_eq⟩

end ClassicalFPP.CompactHecke
