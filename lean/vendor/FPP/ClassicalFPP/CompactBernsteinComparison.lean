import ClassicalFPP.BernsteinLieComparison
import ClassicalFPP.CompactBernsteinProjectivity

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct DirectSum

namespace ClassicalFPP.ProperThetaStableParabolic

open PairHecke

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

private abbrev restrictAmbient :=
  Representations.restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

private abbrev restrictCoefficient :=
  Representations.restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)

set_option maxHeartbeats 1000000 in
/-- The derived Bernstein functors for a parabolic commute with compact Lie restriction. -/
def bernsteinDerived_compactLieIso (n : ℕ) :
    letI : EnoughProjectives (Representations.{u} Q.ambientPair) :=
      PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
    bernsteinDerived D hD hDfin S hS hSfin Q.compactPairRestriction
      P.preservesBracket Q.ambient_preservesBracket n ⋙ restrictAmbient (P := P) hC ≅
    restrictCoefficient Q hC ⋙ bernsteinDerived D hD hDfin S hS hSfin
      (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
      (Q.compactLieAtLeviGroup_preservesBracket hC) n := by
  letI : EnoughProjectives (Representations.{u} Q.ambientPair) :=
    PairHecke.enoughProjectives S hS hSfin Q.ambient_preservesBracket
  letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
    PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
  letI : (restrictAmbient (P := P) hC).PreservesHomology :=
    RationalInduction.restrictLie_preservesHomology P.k P.pairCoordinates (P.compactLiePair hC)
      P.preservesBracket (P.compactLiePair_adjoint hC) (P.compactLiePair_inclusion hC) P.adjoint_differential
  letI : (restrictCoefficient Q hC).PreservesHomology :=
    RationalInduction.restrictLie_preservesHomology P.k Q.ambientPair (Q.compactLieAtLeviGroup hC)
      Q.ambient_preservesBracket (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
      Q.ambient_adjoint_differential
  letI : (restrictCoefficient Q hC).PreservesProjectiveObjects :=
    Q.restrictLeviToCompactLie_preservesProjectiveObjects hC hB l hl h₁
  exact PairHecke.bernsteinDerivedLieRestrictionIso D hD hDfin S hS hSfin P.k
    (Q.compactLiePairRestriction hC) P.preservesBracket (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC)
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC) hC P.adjoint_differential
    (P.pairCoordinates.inclusion_conjugateTangent P.preservesBracket P.adjoint_differential
      (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)))
    Q.compactPairRestriction Q.ambient_preservesBracket rfl n

set_option maxHeartbeats 650000 in
/-- The compact Lie restriction of normalized left cohomological induction
is derived Bernstein induction for the compact Lie algebra. -/
def leftCohomologicalInduction_compactLieIso (n : ℕ) (Z : Representations.{u} Q.leviPair) :
    letI : EnoughProjectives (Representations.{u} (Q.compactLieAtLeviGroup hC)) :=
      PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
    (restrictAmbient (P := P) hC).obj (Q.leftCohomologicalInduction D hD hDfin S hS hSfin n Z) ≅
      (bernsteinDerived D hD hDfin S hS hSfin (Q.compactLiePairRestriction hC)
        (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC) n).obj
        ((restrictCoefficient Q hC).obj (Q.oppositeInducedPair (Q.normalizedLevi Z))) :=
  (Q.bernsteinDerived_compactLieIso D hD hDfin S hS hSfin hC hB l hl h₁ n).app _

end ClassicalFPP.ProperThetaStableParabolic
