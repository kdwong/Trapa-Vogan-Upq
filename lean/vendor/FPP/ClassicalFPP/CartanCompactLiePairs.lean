import ClassicalFPP.CompactCartanPair
import ClassicalFPP.LieInductionCompactBaseChange

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Coord" => ℂ ⊗[ℝ] A₀

/-- The ambient compact Lie algebra with the compact Levi group. -/
def compactLieAtLeviGroup (hC : AlgebraicPointsSeparate Coord) : GKCoordinates B P.k where
  inclusion := (P.compactLiePair hC).inclusion.comp Q.compactInclusion
  adjoint :=
    let _ := (P.compactLiePair hC).adjoint
    Corestrict Q.restriction.toCoalgHom

/-- Changing the compact group commutes with passing to the ambient compact Lie algebra. -/
def compactLiePairRestriction (hC : AlgebraicPointsSeparate Coord) :
    GKCoordinates.CompactRestriction (P.compactLiePair hC) (Q.compactLieAtLeviGroup hC) where
  coordinate := Q.restriction
  tangent := Q.compactInclusion
  inclusion_eq := rfl
  tangent_eq D := (Q.compact_differential D).symm
  adjoint_eq := rfl

theorem compactLieAtLeviGroup_inclusion (hC : AlgebraicPointsSeparate Coord) :
    P.k.incl.comp (Q.compactLieAtLeviGroup hC).inclusion = Q.ambientPair.inclusion := by
  apply LieHom.ext
  intro D
  change (P.k.incl.comp (P.compactLiePair hC).inclusion) (Q.compactInclusion D) =
    Q.ambientPair.inclusion D
  exact (DFunLike.congr_fun (P.compactLiePair_inclusion hC) (Q.compactInclusion D)).trans
    (DFunLike.congr_fun Q.ambient_inclusion D).symm

theorem compactLieAtLeviGroup_adjoint (hC : AlgebraicPointsSeparate Coord) :
    (P.k.incl.toLinearMap.rTensor B).comp (Q.compactLieAtLeviGroup hC).adjoint.coact =
      Q.ambientPair.adjoint.coact.comp P.k.incl.toLinearMap := by
  apply LinearMap.ext
  intro x
  let c := Q.restriction.toCoalgHom.toLinearMap
  let j := P.k.incl.toLinearMap
  let v := (P.compactLiePair hC).adjoint.coact x
  change (j.rTensor B) (c.lTensor P.k v) = Q.ambientPair.adjoint.coact (j x)
  exact (LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor P.k j c).trans
    (LinearMap.lTensor_comp_rTensor P.k j c).symm) v).trans
    ((congrArg (c.lTensor (ℂ ⊗[ℝ] g₀))
      (LinearMap.congr_fun (P.compactLiePair_adjoint hC) x)).trans
      (LinearMap.congr_fun Q.compactPairRestriction.adjoint_eq (j x)).symm)

theorem compactLieAtLeviGroup_preservesBracket (hC : AlgebraicPointsSeparate Coord) :
    EnvelopingCoaction.PreservesBracket (Q.compactLieAtLeviGroup hC).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ Q.ambient_preservesBracket P.k.incl
    Subtype.val_injective (Q.compactLieAtLeviGroup_adjoint hC)

open Representations

instance compactLeviPresentation (hC : AlgebraicPointsSeparate Coord)
    [R : Q.ambientPair.Presentation] : (Q.compactLieAtLeviGroup hC).Presentation :=
  R.subalgebra _ (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation]

private abbrev restrictAmbToCompactLie (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (hC : AlgebraicPointsSeparate Coord) :
    Representations.{u} P.pairCoordinates ⥤ Representations.{u} (P.compactLiePair hC) :=
  restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

private abbrev restrictLeviToCompactLie (hC : AlgebraicPointsSeparate Coord) :
    Representations.{u} Q.ambientPair ⥤ Representations.{u} (Q.compactLieAtLeviGroup hC) :=
  restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
    (Q.compactLieAtLeviGroup_adjoint hC)

private abbrev derivedZuckermanAtCompactLie (hC : AlgebraicPointsSeparate Coord) (n : ℕ) :
    Representations.{u} (Q.compactLieAtLeviGroup hC) ⥤ Representations.{u} (P.compactLiePair hC) :=
  zuckermanDerived (P.compactLiePair_preservesBracket hC)
    (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap n

set_option maxHeartbeats 700000 in
/-- The derived Zuckerman functors for a parabolic restrict to the compact Lie algebra. -/
def zuckermanDerived_compactLieIso (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) (n : ℕ) :
    zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
        Q.restriction.toCoalgHom.toLinearMap n ⋙ restrictAmbToCompactLie P hC ≅
      restrictLeviToCompactLie Q hC ⋙ derivedZuckermanAtCompactLie Q hC n :=
  RationalInduction.zuckermanDerivedLieRestrictionIso (C := ℂ ⊗[ℝ] A₀) (B := B)
    (g := ℂ ⊗[ℝ] g₀) P.k
    Q.compactPairRestriction (Q.compactLiePairRestriction hC) rfl hB
    P.preservesBracket Q.ambient_preservesBracket
    (P.compactLiePair_adjoint hC) (Q.compactLieAtLeviGroup_adjoint hC)
    (P.compactLiePair_inclusion hC) (Q.compactLieAtLeviGroup_inclusion hC)
    P.adjoint_differential Q.ambient_adjoint_differential
    (P.compactLiePair_preservesBracket hC) (Q.compactLieAtLeviGroup_preservesBracket hC) n

private abbrev normalizedCoefficient (Z : Representations.{u} Q.leviPair) : Representations.{u} Q.ambientPair :=
  Q.normalizedCoinduced.{u, u, u} Z

set_option maxHeartbeats 600000 in
/-- The compact Lie restriction of normalized right cohomological induction
is derived Zuckerman induction for the compact Lie algebra. -/
def rightCohomologicalInduction_compactLieIso (hC : AlgebraicPointsSeparate Coord)
    (hB : AlgebraicPointsSeparate B) (n : ℕ) (Z : Representations.{u} Q.leviPair) :
    (restrictAmbToCompactLie P hC).obj (Q.rightCohomologicalInduction n Z) ≅
      (derivedZuckermanAtCompactLie Q hC n).obj
        ((restrictLeviToCompactLie Q hC).obj (normalizedCoefficient Q Z)) :=
  (Q.zuckermanDerived_compactLieIso hC hB n).app (normalizedCoefficient Q Z)

end ClassicalFPP.ProperThetaStableParabolic
