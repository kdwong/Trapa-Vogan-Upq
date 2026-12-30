import ClassicalFPP.CompactBottomCartan
import ClassicalFPP.SectionThreeGoodRangeRealization
import ClassicalFPP.ExternalHermitianCriterion
import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.ParabolicPairConjugation
import ClassicalFPP.CohomologicalBottomLayerMap

/-! The statement of Theorem 2.3 for the algebraic Cartan pair of the paper. -/

noncomputable section

open CategoryTheory LieAlgebra Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical

namespace ClassicalFPP

open RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀


namespace BottomLayerCartan

variable {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)


/-- The actual weight of the determinant line of `𝔲 ∩ 𝔭`. -/
def noncompactShift : C.Weight :=
  letI := Q.noncompactRadicalCoaction C.ambientPoints C.leviPoints
  (LinearMap.trace ℂ Q.noncompactRadicalSubspace).comp
    ((RationalComodule.lieAction (B := B) Q.noncompactRadicalSubspace).toLinearMap.comp C.tangent)

def IsLeviHighestWeight (τ : LeviCompactType B) (ξ : C.Weight) : Prop :=
  letI := τ.action
  let act := RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ)
  ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧ (∀ T, act (C.tangent T) v = ξ T • v) ∧
    ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion Y ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl → act Y v = 0

def IsLeviLowest [Q.ambientPair.Presentation] (Z : Representations.{u} Q.leviPair) (τ : LeviCompactType B)
    (ξ : C.Weight) : Prop :=
  τ.Occurs Z.coaction ∧ C.IsLeviHighestWeight τ ξ ∧
    ∀ (σ : LeviCompactType B) η, σ.Occurs Z.coaction → C.IsLeviHighestWeight σ η →
      D.weightForm (ξ + 2 • C.leviRhoCompact) (ξ + 2 • C.leviRhoCompact) ≤
        D.weightForm (η + 2 • C.leviRhoCompact) (η + 2 • C.leviRhoCompact)

end BottomLayerCartan

/-- An embedding of a specified bottom-layer summand with its Hermitian
form. The common scale accounts for independently normalized forms. -/
structure BottomLayerFormEmbedding {W : Type u} [AddCommGroup W] [Module ℂ W]
    (b : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (c : ℝ) (S : Submodule ℂ W) (T : Submodule ℂ V) where
  map : S →ₗ[ℂ] T
  injective : Function.Injective map
  form_eq : ∀ v w : S, H (map v : V) (map w : V) = (c : ℂ) * b (v : W) (w : W)

variable [P.pairCoordinates.Presentation]

end ClassicalFPP
