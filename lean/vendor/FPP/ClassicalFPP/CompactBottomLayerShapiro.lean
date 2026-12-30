import ClassicalFPP.BernsteinCompactShapiro
import ClassicalFPP.CohomologicalBottomLayerMap
import ClassicalFPP.PairHeckeProjectives

noncomputable section

open CategoryTheory Opposite TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "KPair" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "r" => Q.compactLiePairRestriction hC

/-- The compact opposite-parabolic adjoint coaction preserves brackets. -/
theorem compactOppositeParabolicPair_preservesBracket :
    EnvelopingCoaction.PreservesBracket (O).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _
    (Q.compactLieAtLeviGroup_preservesBracket hC) (J).incl Subtype.val_injective
    (Q.compactOppositeParabolicPair_adjoint hC hB)

/-- The normalized Levi coefficient restricted to the compact opposite parabolic. -/
abbrev compactOppositeLeviCoefficient (Z : Representations.{u} Q.leviPair) : Representations.{u} (O) :=
  (restrictLieFunctor (compactIntersectionIncl (P := P) Q.oppositeParabolic)
    (Q.compactOppositeParabolicPair_intoOpposite_inclusion hC hB)
    (Q.compactOppositeParabolicPair_intoOpposite_adjoint hC hB)).obj
      (Q.inflateOpposite (Q.normalizedLevi Z))

variable (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))

local notation "eM" => PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)

local notation "eO" => PairHecke.enoughProjectives S hS hSfin (Q.compactOppositeParabolicPair_preservesBracket hC hB)

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local instance : FiniteDimensional ℂ (restrictCompact (P := P.compactLiePair hC) (Q := Q.compactLieAtLeviGroup hC) (r) T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "Tᵛ" => finiteDualModule hB (restrictCompact (P := P.compactLiePair hC) (Q := Q.compactLieAtLeviGroup hC) (r) T)
local notation "ResO" => restrictLieFunctor (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
  (Q.compactOppositeParabolicPair_inclusion hC hB) (Q.compactOppositeParabolicPair_adjoint hC hB)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin (r)
  (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC)

/-- The coefficient whose derived coinvariants compute the compact bottom-layer multiplicity. -/
abbrev compactOppositeMultiplicityCoefficient (Z : Representations.{u} Q.leviPair) : Representations.{u} (O) :=
  tensorProduct (Q.compactOppositeLeviCoefficient hC hB Z) ((ResO).obj (Tᵛ)) hB

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compact multiplicities of the actual compact opposite induction are computed
by derived coinvariants of its normalized coefficient on the compact opposite parabolic. -/
def compactOppositeInduced_compactHomIsoDerivedCoinvariant
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    letI := eM; letI := eO
    ModuleCat.of ℂ (T ⟶ ((DB) n).obj (Q.compactOppositeInducedPair hC Z hB)) ≅
      ((coinvariantFunctor (O)).leftDerived n).obj
        (Q.compactOppositeMultiplicityCoefficient hC hB T Z) := by
  letI := eM
  letI := eO
  exact PairHecke.bernsteinCompactHomIsoInducedDerivedCoinvariant D hD hDfin S hS hSfin (r)
    (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC)
    hC hB (P.compactLiePair_full hC) i₀ h₀ T (J) (O)
    (Q.compactOppositeParabolicPair_adjoint hC hB)
    (Q.compactOppositeParabolicPair_inclusion hC hB)
    (Q.compactLieAtLeviGroup_adjoint_differential hC)
    (Q.compactOppositeLeviCoefficient hC hB Z) n

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same computation applies to the actual compact submodule defining
the bottom-layer map, using its verified opposite-parabolic realization. -/
def compactBottomLayer_compactHomIsoDerivedCoinvariant
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    letI := eM; letI := eO
    ModuleCat.of ℂ (T ⟶ ((DB) n).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≅
      ((coinvariantFunctor (O)).leftDerived n).obj
        (Q.compactOppositeMultiplicityCoefficient hC hB T Z) := by
  letI := eM
  letI := eO
  let E := Classical.choose (Q.exists_compactOppositeInducedPair_iso hC Z hB)
  let F := (linearCoyoneda ℂ _).obj (op T)
  exact (F.mapIso (((DB) n).mapIso E)).symm ≪≫
    Q.compactOppositeInduced_compactHomIsoDerivedCoinvariant hC hB
      D hD hDfin S hS hSfin i₀ h₀ T Z n

end ClassicalFPP.ProperThetaStableParabolic
