import AlgebraicFPP.UnitaryCompactUnits
import AlgebraicFPP.CompactMatrixGrading
import AlgebraicFPP.UnitaryCompactConnected
import ClassicalFPP.ConnectedLieSubspaces

/-! The lowest compact type on the extremal line of the block grading. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates

variable {p q : ℕ}
local notation "I" => Fin (p+q)
local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

include C R in
/-- Every nonzero vector in a simple rational compact type generates
the type under the compact Lie algebra. -/
theorem compact_generates (τ : CompactType A) (v : Fin τ.dim → ℂ) (hv : v ≠ 0) :
    letI := τ.action
    ∀ T : Submodule ℂ (Fin τ.dim → ℂ), v ∈ T →
      (∀ x y, y ∈ T → RationalComodule.lieAction (B := ℂ ⊗[ℝ] A)
        (Fin τ.dim → ℂ) x y ∈ T) → ∀ y, y ∈ T := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (K) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI := τ.action
  intro T ht ha y
  let S := lieStableSubcomoduleOfConnected R.separates
    (CompactFactor.unitary_connected C.compact R.separates) T ha
  have hS : S = ⊤ := (τ.simple.2 S).resolve_left fun h ↦ by
    have hm : v ∈ S := ht
    rw [h,TauCeti.Subcomodule.mem_bot] at hm
    exact hv hm
  exact (show y ∈ S by rw [hS]; exact TauCeti.Subcomodule.mem_top _)

/-- The highest line of the lowest compact type is the unique
maximal line for the grading by block heights. -/
theorem lowest_grade (hc : C.HasStandardCompactTypes) (d : UnitaryBlockDatum p q)
    (hd : d.IsValid) (H : K) (hH : C.compactMatrixMap H = heightMatrix d) :
    let μ := d.lowestWeight
    let τ := F.compactType μ hd.2.2.2.2.2.2
    letI := τ.action
    let ρ := RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)
    ∃ v, v ≠ 0 ∧ HighestGrade (ρ H) (∑ i, μ.matrixEntry i * (blockHeight d i : ℂ)) v ∧
      ∀ X (b : (I) → ℂ), C.compactMatrixMap X = diagonal b →
        ρ X v = (∑ i, μ.matrixEntry i * b i) • v := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  obtain ⟨v,hv,hd',he⟩ := C.highest_units hc d.lowestWeight hd.2.2.2.2.2.2
  refine ⟨v,hv,?_,hd'⟩
  exact matrix_highest_grade C.compactMatrixMap C.compactMatrixMap_injective
    (RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)) (UnitarySection.row p q) (blockHeight d)
    d.lowestWeight.matrixEntry (fun X ↦ (C.compactMatrixMap_range _).mp ⟨X,rfl⟩)
    (fun i j h ↦ (C.compactMatrixMap_range _).mpr (single_compact i j h 1))
    (d.height_antitone hd) d.lowest_on_equal_height H hH v hv hd' he
    (C.compact_generates τ v hv)

end UnitaryMatrixCoordinates

end ClassicalFPP
