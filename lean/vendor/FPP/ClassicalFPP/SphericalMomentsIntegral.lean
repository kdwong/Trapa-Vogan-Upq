import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.SectionThreeAlgebraicCompactDerivatives

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SphericalMoments

open WithConv RationalComodule CompactHecke SectionTen ABPTV
open private convolution_apply_right_point
  from ClassicalFPP.SectionThreeAlgebraicCompactDerivatives

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]

/-- For the normalized rank-one integral only bi-invariance is needed.
The coefficient of the trivial representation supplies it on any
linearly reductive compact subgroup. -/
theorem exists_integral (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{0} B) :
    ∃ Λ : Module.Dual ℂ B, Λ 1 = 1 ∧ IsLeftIntegral (toConv Λ) ∧
      ∀ t : Points B, ∀ b, Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b := by
  obtain ⟨D⟩ := nonempty_finiteCoalgebraDecomposition hB hr
  let _ := D.decidable
  let Λ := (localUnit D.summand D.internal {D.trivial}).val.ofConv
  refine ⟨Λ,integralAtTrivial_one D.summand D.internal D.trivial D.trivial_eq,
    integralAtTrivial_left D.summand D.internal D.trivial D.trivial_eq,?_⟩
  intro t b
  have h : IsRightIntegral (toConv Λ) :=
    integralAtTrivial_right D.summand D.internal D.trivial D.trivial_eq
  rw [← convolution_apply_right_point Λ t b]
  change (toConv Λ * toConv t.ofConv.toLinearMap) b = _
  have hu : toConv t.ofConv.toLinearMap (1 : B) = 1 := map_one t.ofConv
  rw [h,hu,one_smul] <;> rfl

end ClassicalFPP.SphericalMoments
