import SharedGK.Normalization.Normalization
import ClassicalFPP.ZuckermanDerived

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

open Representations

local notation "N" => Q.normalizedParabolic
private abbrev leviModules := Representations.{u} Q.leviPair
private abbrev coinducedObject (Z : Q.leviModules) := Q.normalizedCoinduced.{u, u, u} Z
local notation "C" => coinducedObject Q
local notation "Levi" => leviModules Q

/-- Evaluation at the enveloping unit for normalized parabolic coinduction. -/
abbrev normalizedCoinductionCounit (Z : Levi) : (C Z).V →ₗ[ℂ] Z.V :=
  RationalCoinduction.evaluation.{u, u, u} Q.q (N Z) Q.ambient_preservesBracket

local notation "ε" => Q.normalizedCoinductionCounit

theorem normalizedCoinductionCounit_intertwines (Z : Levi) :
    IntertwinesRestriction Q.q.incl LinearMap.id (C Z) (N Z) (ε Z) :=
  (RationalCoinduction.evaluation_isCounit.{u, u, u} Q.q (N Z) Q.ambient_preservesBracket).1

/-- The Lie adjunction determines a unique morphism with a prescribed counit. -/
theorem normalizedCoinduction_lift (Z : Levi) (Y : Representations.{u} Q.ambientPair)
    (f : Y.V →ₗ[ℂ] (N Z).V) (hf : IntertwinesRestriction Q.q.incl LinearMap.id Y (N Z) f) :
    ∃! F : Y.V →ₗ[ℂ] (C Z).V, Y.Intertwines (C Z) F ∧ (ε Z).comp F = f :=
  (RationalCoinduction.evaluation_isCounit.{u, u, u} Q.q (N Z) Q.ambient_preservesBracket).2 Y f hf

/-- Normalization is determinant twist, inflation, and rational Lie coinduction. -/
def normalizedCoinductionFunctor : Levi ⥤ Representations.{u} Q.ambientPair :=
  Q.determinantFunctor ⋙ Q.parabolicInflationFunctor ⋙ Q.lieCoinductionFunctor

instance normalizedCoinductionFunctor_additive : (Q.normalizedCoinductionFunctor).Additive := by
  have : (restrictLieFunctor Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint).Additive :=
    instAdditiveRestrictLieFunctor Q.q.incl Q.parabolic_inclusion Q.parabolic_adjoint
  have : Q.lieCoinductionFunctor.Additive :=
    (RationalCoinduction.lieCoinductionAdjunction Q.q Q.ambientPair Q.parabolicPair
      Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion).right_adjoint_additive
  unfold normalizedCoinductionFunctor
  infer_instance

/-- Evaluation at the unit commutes with each morphism of inducing modules. -/
theorem normalizedCoinductionFunctor_counit {Z W : Levi} (f : Z ⟶ W) :
    (ε W).comp (linearMap ((Q.normalizedCoinductionFunctor).map f)) =
      (linearMap f).comp (ε Z) :=
  RationalCoinduction.lieCoinduction_map_counit Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion (Q.normalizedParabolicMap f)

theorem normalizedCoinduction_hom_ext {Z : Levi} {Y : Representations.{u} Q.ambientPair}
    {f g : Y ⟶ C Z} (hfg : (ε Z).comp (linearMap f) = (ε Z).comp (linearMap g)) :
    f = g :=
  RationalCoinduction.hom_ext_of_evaluation Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion (Z := N Z) hfg

variable [P.pairCoordinates.Presentation]

/-- The normalized right cohomological induction functor in degree $n$. -/
def rightCohomologicalInductionFunctor (n : ℕ) : Levi ⥤ Representations.{u} P.pairCoordinates :=
  Q.normalizedCoinductionFunctor ⋙ zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap n

@[simp] theorem rightCohomologicalInductionFunctor_obj (n : ℕ) (Z : Levi) :
    (Q.rightCohomologicalInductionFunctor n).obj Z = Q.rightCohomologicalInduction n Z := rfl

end ClassicalFPP.ProperThetaStableParabolic
