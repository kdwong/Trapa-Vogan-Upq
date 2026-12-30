import ClassicalFPP.ProductMultiplicityPair
import ClassicalFPP.ProductMultiplicityBounds

noncomputable section

open WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ A₂ G H A V : Type u} {g : Type*}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [Group G] [Group H] [Ring A] [Algebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₂) g} [P.Presentation] (X : Representations.{u} P)
  [Module A X.V] [IsScalarTower ℂ A X.V]
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
  (hε₂ : SeparatingPointFamily fun h => (ε₂ h).ofConv)

set_option quotPrecheck false
local notation "J[" X "," ε "]" =>
  jointActionAlgebra ((pointRepresentation (X).coaction).comp ε) (X).action
local notation "κ[" X "," ε "]" =>
  jointActionCompactHom ((pointRepresentation (X).coaction).comp ε) (X).action

variable [SMulCommClass A J[X, ε₂] X.V] [IsSimpleModule J[X, ε₂] (V →ₗ[A] X.V)]
  [TopologicalSpace (G × H)] [IsTopologicalGroup (G × H)]
  [T2Space (G × H)] [CompactSpace (G × H)] [MeasurableSpace (G × H)] [BorelSpace (G × H)]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The multiplicity factor in the external tensor decomposition is an algebraic
Harish-Chandra module: admissibility comes from joint compact multiplicities,
and finite generation comes from the existing simple joint-action theorem. -/
theorem multiplicityGK_isHarishChandra
    (v : V) (hv : v ≠ 0)
    (c : RationalRepresentation A₀ X.V) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hc : ∀ a, Continuous fun k => (ε k).ofConv a)
    (κ₁ : G →* A)
    (h₁ : ∀ h m, κ₁ h • m = atPoint (ε (h, 1)).ofConv c m)
    (h₂ : ∀ h m, atPoint (ε₂ h).ofConv X.coaction m = atPoint (ε (1, h)).ofConv c m)
    (τ : Representation ℂ G U)
    (hvτ : v ∈ isotypic τ (algebraActionRepresentation κ₁ V)) :
    (multiplicityGK (A := A) (V := V) X ε₂ hε₂ v hv).IsHarishChandra := by
  rw [Representations.isHarishChandra_iff]
  constructor
  · exact multiplicityGK_finitelyGenerated (A := A) (V := V) X ε₂ hε₂ v hv
  · exact moduleHom_hasFiniteMultiplicities (A := A) (B := J[X, ε₂]) (V := V) (M := X.V)
      c hadm ε hε hc κ₁ κ[X, ε₂]
      h₁ (fun h m => h₂ h m) τ v hv hvτ _ ε₂ hε₂
      (multiplicityGK_atPoint (A := A) (V := V) X ε₂ hε₂ v hv)

end ClassicalFPP
