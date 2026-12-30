import ClassicalFPP.ParabolicInflation
import ClassicalFPP.ParabolicRationalCoefficients
import ClassicalFPP.RationalInducedPair

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups TauCeti.Comodule

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{v} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "d" => (Z.action.comp Q.oppositeLeviProjection)
local notation "I" => compactLieInducedModule Q.oppositeParabolic d
local notation "N" => compactLieInductionRelations Q.oppositeParabolic d
local notation "π" => Q.envelopingProjection

private theorem inducing_covariance :
    letI := Q.oppositePair.adjoint
    letI := Z.coaction
    (TensorProduct.lift (d).toLinearMap).rTensor B ∘ₗ (tensor ℂ B Q.oppositeParabolic Z.V).coact =
      Z.coact.comp (TensorProduct.lift (d).toLinearMap) := by
  have e := RationalInduction.inducing_covariance Q.oppositeParabolic Q.oppositePair
    (Q.inflateOpposite Z)
  unfold inflateOpposite Representations.coact at e
  rw [Representations.inflate_coaction] at e
  exact e

/-- Rational compact Levi coaction on induction from the opposite parabolic. -/
abbrev oppositeInducedCoaction : TauCeti.Comodule ℂ B I :=
  RationalInduction.coaction Q.oppositeParabolic d Q.ambientPair.adjoint Q.ambient_preservesBracket
    Q.oppositePair.adjoint Z.coaction Q.oppositePair_adjoint (Q.inducing_covariance Z)

/-- The inducing vectors admit the original rational compact Levi action. -/
theorem oppositeGenerator_rational :
    (compactLieInducedGenerator Q.oppositeParabolic d).rTensor B ∘ₗ Z.coact =
      (Q.oppositeInducedCoaction Z).coact.comp (compactLieInducedGenerator Q.oppositeParabolic d) :=
  RationalInduction.generator_rational Q.oppositeParabolic d Q.ambientPair.adjoint Q.ambient_preservesBracket
    Q.oppositePair.adjoint Z.coaction Q.oppositePair_adjoint (Q.inducing_covariance Z)

private theorem coefficient_kills_relations :
    (N).restrictScalars ℂ ≤ LinearMap.ker (Q.envelopingCoefficient Z) := by
  apply RationalInduction.relations_le_ker_of_balanced
  intro a X v
  simp only [envelopingCoefficient_tmul]
  rw [Q.envelopingProjection_right_opposite, map_mul, Module.End.mul_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Evaluation at the enveloping unit for the opposite-parabolic comparison,
defined on the balanced rational induction quotient. -/
def comparisonCounit : I →ₗ[ℂ] Z.V :=
  ((N).restrictScalars ℂ).liftQ (Q.envelopingCoefficient Z) (Q.coefficient_kills_relations Z)

@[simp] theorem comparisonCounit_mk (w : U 𝔤 ⊗[ℂ] Z.V) :
    Q.comparisonCounit Z ((N).mkQ w) = Q.envelopingCoefficient Z w := rfl

theorem comparisonCounit_generator (v : Z.V) :
    Q.comparisonCounit Z (compactLieInducedGenerator Q.oppositeParabolic d v) = v := by
  change Q.comparisonCounit Z ((N).mkQ ((1 : U 𝔤) ⊗ₜ[ℂ] v)) = _
  rw [Q.comparisonCounit_mk, Q.envelopingCoefficient_tmul, ParabolicPBW.projection_one,
    map_one, Module.End.one_apply]

/-- The comparison counit is a map of rational compact Levi modules. -/
theorem comparisonCounit_rational :
    (Q.comparisonCounit Z).rTensor B ∘ₗ (Q.oppositeInducedCoaction Z).coact =
      Z.coact.comp (Q.comparisonCounit Z) := by
  let _ := Q.ambientEnvelopingCoaction
  let _ := Z.coaction
  let _ := tensor ℂ B (U 𝔤) Z.V
  let F : Hom ℂ B (U 𝔤 ⊗[ℂ] Z.V) Z.V :=
    ⟨Q.envelopingCoefficient Z, Q.envelopingCoefficient_rational Z⟩
  let S := RationalInduction.relationSubcomodule Q.oppositeParabolic d
    Q.ambientPair.adjoint Q.ambient_preservesBracket Q.oppositePair.adjoint Z.coaction
    Q.oppositePair_adjoint (Q.inducing_covariance Z)
  let _ := RationalComodule.quotient S
  exact (RationalComodule.liftQuotient S F (Q.coefficient_kills_relations Z)).map_coact

set_option maxHeartbeats 500000 in
/-- The comparison counit intertwines the original parabolic Lie algebra. -/
theorem comparisonCounit_parabolic (X : Q.q) (w : I) :
    Q.comparisonCounit Z (ι (X : 𝔤) • w) =
      Z.action (Q.projection X) (Q.comparisonCounit Z w) := by
  obtain ⟨t, rfl⟩ := (N).mkQ_surjective w
  rw [← (N).mkQ.map_smul, Q.comparisonCounit_mk, Q.comparisonCounit_mk]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [smul_add, map_add, ht, hu]
  | tmul a v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, Q.envelopingCoefficient_tmul,
      Q.envelopingCoefficient_tmul]
    have hi : ι (X : 𝔤) = inc Q.q.incl (ι X) :=
      (TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ Q.q.incl X).symm
    rw [hi, ParabolicPBW.projection_left, map_mul, Module.End.mul_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply]

end ClassicalFPP.ProperThetaStableParabolic
