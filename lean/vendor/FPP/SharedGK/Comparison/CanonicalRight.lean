import SharedGK.Modules.Basic
import SharedGK.Comparison.CanonicalLie
import SharedGK.Comparison.CanonicalZuckerman
import SharedGK.Subquotients.JointIsomorphism
import SharedGK.ParabolicPairs.RightInduction

/-! Normalized right cohomological induction, in every degree. -/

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

/-- The comparison is the composite of the isomorphism of normalized
coinduction with the derived isomorphism of the two right adjoints. -/
def rightInductionIdentity (n : ℕ) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    Q.rightCohomologicalInductionFunctor n ≅ rightInduction Q ha hb n := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  exact Functor.isoWhiskerLeft _ (zuckermanIdentity Q ha hb n) ≪≫
    Functor.isoWhiskerRight (normalizedCoinductionIdentity Q hb) _

abbrev induced (n : ℕ) (Z : GK.{0} (levi Q hb)) : GK.{0} (ambient P ha) :=
  (rightInduction Q ha hb n).obj Z

def rightInductionIso (n : ℕ) (Z : GK.{0} (levi Q hb)) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    Q.rightCohomologicalInduction n Z ≅ induced Q ha hb n Z :=
  (rightInductionIdentity Q ha hb n).app Z

theorem induced_joint_subquotient_iff (n : ℕ) (Z : GK.{0} (levi Q hb))
    (Y : JointRepresentation.{0} (Points (ℂ ⊗[ℝ] A₀)) (ℂ ⊗[ℝ] g₀)) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    Y.IsJointSubquotient (Q.rightCohomologicalInduction n Z).toJointRepresentation (ambient P ha) ↔
      Y.IsJointSubquotient (induced Q ha hb n Z).toJointRepresentation (ambient P ha) :=
  GK.jointSubquotient_iff_of_iso Y (rightInductionIso Q ha hb n Z)

end ClassicalFPP.ABPTV
