import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.CompactLevi
import SharedGK.DerivedFunctors.RightDerived

/-! Normalized cohomological induction for a proper θ-stable parabolic. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

/-- Normalization by the determinant of the nilradical, Lie coinduction,
and the right derived Zuckerman functor. -/
abbrev rightInduction (n : ℕ) : GK.{0} (levi Q hb) ⥤ GK.{0} (ambient P ha) :=
  (compactMap Q ha hb).rightCohomologicalInduction (positiveProjection Q hb) n

end ClassicalFPP.ABPTV
