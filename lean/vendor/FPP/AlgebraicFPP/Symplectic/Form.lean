import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.Symplectic.Scalar

/-! Normalization on the first noncompact level of an algebraic Harish–Chandra module. -/

noncomputable section
open Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

namespace ClassicalFPP.ABPTV.InvariantHermitianForm
open RationalComodule

universe u
variable {A₀ g₀ : Type u} {K : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀] [Group K]
  {P : CartanPair A₀ g₀} {ρ : P.pairCoordinates.Presentation} {X : HC.{u} ρ.pair}
  (H : InvariantHermitianForm (P := P) ρ X)
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
  (κ : K → A₀ →ₐ[ℝ] ℝ) (hκ : ∀ k, (ε k).ofConv = complexPoint A₀ (κ k))

local notation "M" => inCoordinates (P := P.pairCoordinates) ρ X

/-- The invariant form is positive definite on the sum of the lowest
isotypic spaces and the full isotypic spaces of their neighbors. -/
def PositiveOnFirstNoncompactLevel (D : CompactWeightData P) : Prop :=
  ∀ v ∈ firstLevel (P := P) ρ D X, v ≠ 0 → 0 < (H.toForm v v).re

theorem firstLevel_sum (D : CompactWeightData P) :
    firstLevel (P := P) ρ D X =
      ⨆ σ : CompactType A₀, ⨆ (_ : ∃ τ, D.IsLowest (M).coaction τ ∧
        (σ = τ ∨ D.IsNeighbor τ σ)), σ.isotypic (M).coaction := by
  have hσ (σ : CompactType A₀) :
      ClassicalFPP.isotypic (ρ.action σ.action) X.obj.compactAction =
        σ.isotypic (M).coaction :=
    inCoordinates_isotypic (S := P.pairCoordinates) ρ X σ
  have hτ (τ : CompactType A₀) : D.IsLowestJoint ρ X.obj.toJointRepresentation τ ↔
      D.IsLowest (M).coaction τ :=
    D.lowest_joint_iff (R := ρ) (M) τ
  simp only [firstLevel, hσ, hτ, neighbor_iff]

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

include hε hκ in
/-- The first noncompact level includes full types, so its invariant restriction is nondegenerate. -/
theorem firstNoncompactLevel_nondegenerate
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hH : H.Nondegenerate) (D : CompactWeightData P) :
    (H.toForm.domRestrict₁₂ (firstLevel (P := P) ρ D X)
      (firstLevel (P := P) ρ D X)).Nondegenerate := by
  rw [firstLevel_sum]
  exact CompactType.isotypic_sum_nondegenerate_of_compactPoints
    (fun σ ↦ ∃ τ, D.IsLowest (M).coaction τ ∧ (σ = τ ∨ D.IsNeighbor τ σ))
    (M).coaction ε hε hc H.toForm hH H.property.1 (form_invariant H ε κ hκ)

include hε hκ in
/-- A first noncompact level without opposite signs becomes positive after one real rescaling. -/
theorem firstNoncompactLevel_positive_after_rescaling [Module ℝ X.obj.V] [IsScalarTower ℝ ℂ X.obj.V]
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hH : H.Nondegenerate) (D : CompactWeightData P)
    (hi : ¬ IndefiniteOn H.toForm (firstLevel (P := P) ρ D X)) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ v ∈ firstLevel (P := P) ρ D X, v ≠ 0 →
      0 < (((r : ℂ) • H.toForm) v v).re :=
  positive_after_real_rescaling_on H.toForm H.property.1 (firstLevel (P := P) ρ D X)
    (firstNoncompactLevel_nondegenerate H ε hε κ hκ hc hH D) hi


end ClassicalFPP.ABPTV.InvariantHermitianForm
