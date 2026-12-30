import ClassicalFPP.CompactBottomLayerShapiro
import ClassicalFPP.RelativePairCoinvariantHomology

noncomputable section

open CategoryTheory Opposite WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "M" => Q.compactLieAtLeviGroup hC

/-- The compact Levi tangent algebra inside the compact opposite parabolic. -/
def compactOppositeLeviTangent : LieSubalgebra ℂ (J) := (O).inclusion.range

local notation "H" => Q.compactOppositeLeviTangent hC hB

private theorem compactOppositeLeviTangent_atPoint_mem
    (p : B →ₐ[ℂ] ℂ) {x : J} (hx : x ∈ H) : atPoint p (O).adjoint x ∈ H := by
  obtain ⟨D, rfl⟩ := hx
  refine ⟨conjugateTangent (toConv p) D, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  let j := (P.k.incl.comp (J).incl).toLinearMap
  have hj (d : AlgebraicGroupLieAlgebra ℂ B) : j ((O).inclusion d) = Q.ambientPair.inclusion d :=
    DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) d
  change j ((O).inclusion (conjugateTangent (toConv p) D)) =
    j (atPoint p (O).adjoint ((O).inclusion D))
  calc
    _ = Q.ambientPair.inclusion (conjugateTangent (toConv p) D) := hj _
    _ = atPoint p Q.ambientPair.adjoint (Q.ambientPair.inclusion D) :=
      (Q.ambientPair.inclusion_conjugateTangent Q.ambient_preservesBracket
        Q.ambient_adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (toConv p) D).symm
    _ = atPoint p Q.ambientPair.adjoint (j ((O).inclusion D)) := congrArg _ (hj D).symm
    _ = P.k.incl (atPoint p (M).adjoint ((J).incl ((O).inclusion D))) :=
      atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) _
    _ = _ := congrArg P.k.incl
      (atPoint_natural p (J).incl.toLinearMap (Q.compactOppositeParabolicPair_adjoint hC hB) _)

private def compactOppositeLeviTangentSubcomodule :
    letI := (O).adjoint
    TauCeti.Subcomodule ℂ B (J) :=
  subcomoduleOfAlgebraicPoints hB (O).adjoint (H).toSubmodule
    (fun p _ hx ↦ Q.compactOppositeLeviTangent_atPoint_mem hC hB p hx)

/-- The compact Levi tangent algebra with its rational compact group action. -/
def compactOppositeLeviTangentPair : GKCoordinates B (H) where
  inclusion := (O).inclusion.rangeRestrict
  adjoint :=
    letI := (O).adjoint
    TauCeti.Subcomodule.instComodule (Q.compactOppositeLeviTangentSubcomodule hC hB)

local notation "HPair" => Q.compactOppositeLeviTangentPair hC hB

theorem compactOppositeLeviTangentPair_full : Function.Surjective (HPair).inclusion :=
  (O).inclusion.surjective_rangeRestrict

theorem compactOppositeLeviTangentPair_inclusion :
    (H).incl.comp (HPair).inclusion = (O).inclusion := LieHom.ext fun _ ↦ rfl

theorem compactOppositeLeviTangentPair_adjoint :
    ((H).incl.toLinearMap.rTensor B).comp (HPair).adjoint.coact =
      (O).adjoint.coact.comp (H).incl.toLinearMap :=
  letI := (O).adjoint
  (TauCeti.Subcomodule.subtype (Q.compactOppositeLeviTangentSubcomodule hC hB)).map_coact

/-- Differentiation of the adjoint coaction on the compact opposite parabolic. -/
theorem compactOppositeParabolicPair_adjoint_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (x : J) :
    LinearMap.tensorComponent (tangentFunctional B D) ((O).adjoint.coact x) =
      ⁅(O).inclusion D, x⁆ := by
  letI := (O).adjoint
  letI := (M).adjoint
  let j : TauCeti.Comodule.Hom ℂ B (J) P.k :=
    ⟨(J).incl.toLinearMap, Q.compactOppositeParabolicPair_adjoint hC hB⟩
  apply Subtype.ext
  have h := (differential_natural D j x).symm
  have he := Q.compactLieAtLeviGroup_adjoint_differential hC D (j x)
  have hz := DFunLike.congr_fun (Q.compactOppositeParabolicPair_inclusion hC hB) D
  exact h.trans (he.trans (congrArg (fun z ↦ ⁅z, j x⁆) hz.symm))

instance compactOppositeLeviPresentation : (HPair).Presentation :=
  (inferInstance : (O).Presentation).subalgebra _
    (Q.compactOppositeLeviTangentPair_inclusion hC hB)
    (Q.compactOppositeLeviTangentPair_adjoint hC hB)

variable [DecidableEq ι] [DecidableEq κ]
  (D : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "eM" => PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
local notation "hO" => Q.compactOppositeParabolicPair_preservesBracket hC hB
local notation "eO" => PairHecke.enoughProjectives S hS hSfin (hO)
local notation "DB" => PairHecke.bernsteinDerived D hD hDfin S hS hSfin
  (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual compact bottom-layer multiplicity is compact relative homology
on the compact opposite parabolic, with its normalized tensor coefficient. -/
def compactBottomLayer_compactHomIsoRelativeHomology
    (Z : Representations.{u} Q.leviPair) (n : ℕ) :
    letI := eM; letI := eO
    ModuleCat.of ℂ (T ⟶ ((DB) n).obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≅
      (LieCochain.compactPairRelativeChainComplex (H) (O) (HPair) (hO)
        (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB
        (Q.compactOppositeMultiplicityCoefficient hC hB T Z)).homology n := by
  letI := eM
  letI := eO
  let Y := Q.compactOppositeMultiplicityCoefficient hC hB T Z
  let A := ProjectiveResolution.of Y
  exact Q.compactBottomLayer_compactHomIsoDerivedCoinvariant hC hB
      D hD hDfin S hS hSfin i₀ h₀ T Z n ≪≫
    A.isoLeftDerivedObj (coinvariantFunctor (O)) n ≪≫
    LieCochain.relativePairCoinvariantHomologyIso (H) (O) (HPair) (hO)
      (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB
      (Q.compactOppositeLeviTangentPair_inclusion hC hB)
      (Q.compactOppositeParabolicPair_adjoint_differential hC hB)
      (Q.compactOppositeLeviTangentPair_full hC hB) l hl h₁ Y A n

end ClassicalFPP.ProperThetaStableParabolic
