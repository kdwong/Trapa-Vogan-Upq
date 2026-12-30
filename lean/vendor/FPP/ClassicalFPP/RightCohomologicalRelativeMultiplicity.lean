import ClassicalFPP.CompactLeviTangentPair
import ClassicalFPP.RelativePairCoefficients

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Representations Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "KPair" => P.compactLiePair hC
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "r" => Q.compactLiePairRestriction hC

private abbrev restrictedCompactType (T : Representations.{u} KPair) : Representations.{u} MPair :=
  restrictCompact (r) T

private abbrev restrictInducedCompact (n : ℕ) (Z : Representations.{u} Q.leviPair) : Representations.{u} KPair :=
  (restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)).obj
    (Q.rightCohomologicalInduction n Z)

private abbrev compactNormalizedCoefficient (Z : Representations.{u} Q.leviPair) : Representations.{u} MPair :=
  (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)).obj (Q.normalizedCoinduced.{u, u, u} Z)

private abbrev compactInduction (n : ℕ) (Z : Representations.{u} Q.leviPair) : Representations.{u} KPair :=
  (zuckermanDerived (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC) (r).coordinate.toCoalgHom.toLinearMap n).obj
      (compactNormalizedCoefficient Q hC Z)

private abbrev compactMultiplicityCohomology
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (Z : Representations.{u} Q.leviPair) (n : ℕ) : ModuleCat.{u} ℂ :=
    letI : FiniteDimensional ℂ (restrictedCompactType Q hC T).V :=
      inferInstanceAs (FiniteDimensional ℂ T.V)
    (LieCochain.relativePairCochainComplex (Q.compactLeviTangent hC) (MPair) (HPair)
      (Q.compactLieAtLeviGroup_preservesBracket hC) (Q.compactLeviTangentPair_adjoint hC hB)
      hB (Q.compactLeviTangentPair_inclusion hC hB)
      (Q.compactLieAtLeviGroup_adjoint_differential hC)
      ((tensorRight (finiteDualModule hB (restrictedCompactType Q hC T)) hB).obj
        (compactNormalizedCoefficient Q hC Z))
      (Q.compactLeviTangentPair_full hC hB)).homology n

set_option maxHeartbeats 1000000 in
/-- The relative cohomology comparison for the induction of the restricted
normalized coefficient. -/
abbrev compactMultiplicityCohomologyIso
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ compactInduction Q hC n Z) ≅
      compactMultiplicityCohomology Q hC hB T Z n := by
  let _ : EnoughInjectives (Representations.{u} MPair) :=
    enoughInjectives (Q.compactLieAtLeviGroup_preservesBracket hC)
  let V := compactNormalizedCoefficient Q hC Z
  let I := CategoryTheory.InjectiveResolution.of V
  exact LieCochain.zuckermanCompactHomIsoRelativeCohomology (Q.compactLeviTangent hC) (MPair) (HPair)
      (Q.compactLieAtLeviGroup_preservesBracket hC) (Q.compactLeviTangentPair_adjoint hC hB)
      hB (Q.compactLeviTangentPair_inclusion hC hB) (Q.compactLieAtLeviGroup_adjoint_differential hC)
      (Q.compactLeviTangentPair_full hC hB) hBred (r) (P.compactLiePair_preservesBracket hC)
      (P.compactLiePair_full hC) hCred T V I n

set_option maxHeartbeats 1000000 in
/-- Compact multiplicities of normalized right cohomological induction are computed
by relative Chevalley–Eilenberg cohomology with the normalized coefficient. -/
def rightCohomologicalInduction_compactHomIsoRelativeCohomology
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ restrictInducedCompact Q hC n Z) ≅
      compactMultiplicityCohomology Q hC hB T Z n :=
  (((linearCoyoneda ℂ _).obj (Opposite.op T)).mapIso
    (Q.rightCohomologicalInduction_compactLieIso hC hB n Z)) ≪≫
      compactMultiplicityCohomologyIso Q hC hB hCred hBred T Z n

set_option maxHeartbeats 2000000 in
/-- Evaluation of the relative-cohomology comparison is evaluation after
transporting the intertwiner to compact Lie restriction. -/
theorem rightCohomologicalInduction_compactHomIsoRelativeCohomology_apply
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (T : Representations.{u} KPair) [FiniteDimensional ℂ T.V]
    (Z : Representations.{u} Q.leviPair) (n : ℕ) (f : T ⟶ restrictInducedCompact Q hC n Z) :
    (Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB hCred hBred T Z n).hom f =
      (compactMultiplicityCohomologyIso Q hC hB hCred hBred T Z n).hom
        (f ≫ (Q.rightCohomologicalInduction_compactLieIso hC hB n Z).hom) := rfl

end ClassicalFPP.ProperThetaStableParabolic
