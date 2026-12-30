import SharedGK.Modules.Basic
import ClassicalFPP.ZuckermanLieRestrictionTensorEvaluation
import ClassicalFPP.CompactCrossTensorEvaluation

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "r" => Q.compactLiePairRestriction hC
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "U" => (ResK).obj
  (adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential)
local notation:max "T₀" T:arg => restrictCompact (r) T
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB

local instance : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ 𝔤)
local instance (T : Representations.{u} (K)) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T (U) hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (U).V))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transposed adjoint coefficient for the compact pair evaluates by
the original ambient Lie algebra action. -/
theorem cohomologicalCompactAdjointCoefficient_eval
    (X : Representations.{u} Q.ambientPair) (v : X.V) (x : 𝔤) :
    tensorDualEval hB (T₀ (U)) ((ResM).obj X)
        (linearMap (Q.cohomologicalCompactAdjointCoefficient hC hB X) v) x =
      X.action x v := by
  let A := adjointModule P.pairCoordinates P.preservesBracket P.adjoint_differential
  let A₀ := restrictCompact Q.compactPairRestriction A
  letI : FiniteDimensional ℂ A.V := inferInstanceAs (FiniteDimensional ℂ 𝔤)
  letI : FiniteDimensional ℂ A₀.V := inferInstanceAs (FiniteDimensional ℂ 𝔤)
  let ν := restrictedAdjointAction Q.compactPairRestriction
    P.preservesBracket P.adjoint_differential hB
  let f := (transposeTensorEvaluation hB A₀ ν).app X
  refine (zuckermanLieRestrictionCoefficient_eval P.k Q.compactPairRestriction (r) rfl hB
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC) A X
    (linearMap f v) x).trans ?_
  exact (transposeTensorEvaluation_apply hB A₀ ν X v x).trans
    (restrictedAdjointAction_apply Q.compactPairRestriction P.preservesBracket
      P.adjoint_differential hB X v x)

variable {T T' : Representations.{u} (P.compactLiePair hC)}
  [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]

local notation "TU" => tensorProduct T (U) hC
local notation:max "Φ" X:arg => (G T).map (Q.cohomologicalCompactAdjointCoefficient hC hB X) ≫
  (restrictCompactTensorDualCompIso (r) hC hB T (U)).hom.app ((ResM).obj X)
local notation:max "Ψ" X:arg b:arg => tensorRightFactorMap hB ((ResM).obj X)
  (finiteDualModuleMap hB ((restrictCompactFunctor (r)).map b))

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the cochain coefficients, the action between two compact types is
the linear extension of the ambient Lie action evaluated on pure tensors. -/
theorem cohomologicalCompactCrossCoefficient_eval
    (X : Representations.{u} Q.ambientPair) (b : T' ⟶ (TU))
    (z : ((G T).obj ((ResM).obj X)).V) (v' : T'.V) :
    tensorDualEval hB (T₀ T') ((ResM).obj X)
        (linearMap (Φ X ≫ Ψ X b) z) v' =
      TensorProduct.lift
        (LinearMap.flip X.action.toLinearMap ∘ₗ
          (tensorDualEval hB (T₀ T) ((ResM).obj X) z))
        (linearMap b v') := by
  exact compactCrossTensorEvaluation hC hB (r) T (U) ((ResM).obj X)
    (Q.cohomologicalCompactAdjointCoefficient hC hB X) X.action.toLinearMap
    (Q.cohomologicalCompactAdjointCoefficient_eval hC hB X) b z v'

end ClassicalFPP.ProperThetaStableParabolic
