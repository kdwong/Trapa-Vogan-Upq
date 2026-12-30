import ClassicalFPP.ProductMultiplicityHarishChandra
import ClassicalFPP.CompactTypeExistence

noncomputable section

open Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₀ A₁ A₂ G H A V : Type u} {g : Type*}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [Ring A] [Algebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₂) g} [P.Presentation] (X : Representations.{u} P)
  [Module A X.V] [IsScalarTower ℂ A X.V]
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
  (hε₂ : SeparatingPointFamily fun h => (ε₂ h).ofConv)

set_option quotPrecheck false
local notation "J[" X "," ε "]" =>
  jointActionAlgebra ((pointRepresentation (X).coaction).comp ε) (X).action

variable [SMulCommClass A J[X, ε₂] X.V] [IsSimpleModule J[X, ε₂] (V →ₗ[A] X.V)]
  [TopologicalSpace (G × H)] [IsTopologicalGroup (G × H)]
  [T2Space (G × H)] [CompactSpace (G × H)] [MeasurableSpace (G × H)] [BorelSpace (G × H)]

/-- A rational simple first factor supplies the nonzero compact-type vector
needed to construct the irreducible Harish-Chandra multiplicity factor in
Corollary 10.2. No compact type or vector is assumed chosen in advance. -/
theorem exists_irreducible_harishChandra_multiplicityFactor
    (d₁ : RationalRepresentation A₁ V)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (κ₁ : G →* A) (hd₁ : ∀ k v, atPoint (ε₁ k).ofConv d₁ v = κ₁ k • v)
    (c : RationalRepresentation A₀ X.V) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hc : ∀ a, Continuous fun k => (ε k).ofConv a)
    (h₁ : ∀ k m, κ₁ k • m = atPoint (ε (k, 1)).ofConv c m)
    (h₂ : ∀ k m, atPoint (ε₂ k).ofConv X.coaction m = atPoint (ε (1, k)).ofConv c m) :
    ∃ (v : V) (hv : v ≠ 0),
      (multiplicityGK (A := A) (V := V) X ε₂ hε₂ v hv).IsHarishChandra ∧
      (multiplicityGK (A := A) (V := V) X ε₂ hε₂ v hv).IsIrreducible := by
  let : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType d₁
  let _ := τ.action
  let _ := d₁
  obtain ⟨f, hf⟩ := hτ
  have hv : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hv
  let π := (pointRepresentation τ.action).comp ε₁
  let F : IntertwiningMap π (algebraActionRepresentation κ₁ V) :=
    ⟨f.toLinearMap, fun k => LinearMap.ext fun w =>
      (atPoint_natural (ε₁ k).ofConv f.toLinearMap f.map_coact w).symm.trans (hd₁ k (f w))⟩
  exact ⟨f v, hv,
    multiplicityGK_isHarishChandra (A := A) (V := V) X ε₂ hε₂
      (f v) hv c hadm ε hε hc κ₁ h₁ h₂ π ⟨F ⊗ₜ[ℂ] v, rfl⟩,
    multiplicityGK_irreducible (A := A) (V := V) X ε₂ hε₂ (f v) hv⟩

end ClassicalFPP
