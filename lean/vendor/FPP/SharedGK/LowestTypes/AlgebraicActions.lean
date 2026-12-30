import SharedGK.Modules.Basic
import ClassicalFPP.RationalFirstLevel
import SharedGK.Subquotients.Constituents

/-! Lowest compact types and uniqueness of the selected subquotient. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP

universe u

namespace CompactType

variable {A₀ g : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g}
  [R : P.Presentation] (δ : CompactType A₀)

theorem occurs_iff_containsType (Y : Representations.{u} P) :
    δ.Occurs Y.coaction ↔ Y.toJointRepresentation.ContainsType (R.action δ.action) := by
  letI := Y.coaction
  letI := δ.action
  change _ ↔ ∃ f : (R.action δ.action).IntertwiningMap Y.compactAction, f.toLinearMap ≠ 0
  rw [← Y.action_coaction]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨R.homEquiv δ.action Y.coaction f, hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨(R.homEquiv δ.action Y.coaction).symm f, hf⟩

end CompactType

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] {P : CartanPair A₀ g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

namespace CompactWeightData

variable (D : CompactWeightData P)

/-- A highest weight of minimal cost among the occurring rational types. -/
def IsLowestJoint (R : P.pairCoordinates.Presentation)
    (Y : JointRepresentation.{u} R.K 𝔤) (δ : CompactType A₀) : Prop :=
  Y.ContainsType (R.action δ.action) ∧ ∃ μ, D.IsHighestWeight δ μ ∧
    ∀ (σ : CompactType A₀) ν, Y.ContainsType (R.action σ.action) →
      D.IsHighestWeight σ ν → D.cost μ ≤ D.cost ν

variable [R : P.pairCoordinates.Presentation]

theorem lowest_joint_iff (X : Representations.{u} P.pairCoordinates) (δ : CompactType A₀) :
    D.IsLowestJoint R X.toJointRepresentation δ ↔ D.IsLowest X.coaction δ := by
  simp only [IsLowestJoint, IsLowest, CompactType.occurs_iff_containsType]

end CompactWeightData

namespace Representations

variable [R : P.pairCoordinates.Presentation]
  (X M : Representations.{u} P.pairCoordinates) (δ : CompactType A₀)

/-- Uniqueness of the simple constituent with the prescribed lowest type. -/
theorem unique_joint_constituent
    (hu : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      IsSubquotient Y M → δ.Occurs Y.coaction → Nonempty (X ≅ Y)) :
    ∀ Y : JointRepresentation.{u} R.K 𝔤, Y.JointlyIrreducible →
      Y.IsJointSubquotient M.toJointRepresentation R.pair → Y.ContainsType (R.action δ.action) →
      X.toJointRepresentation.IsIsomorphic Y := by
  intro Y hs hq hδ
  let Z : Representations.{u} P.pairCoordinates := ofActions hq.1
  exact (GK.nonempty_iso_iff X Z).mp (hu Z (Z.simple_iff.mpr hs)
    ((joint_subquotient_iff Z M).mp hq) ((δ.occurs_iff_containsType Z).mpr hδ))

end Representations
end ClassicalFPP
