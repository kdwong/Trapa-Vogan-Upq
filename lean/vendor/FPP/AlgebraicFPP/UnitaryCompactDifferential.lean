import ClassicalFPP.UnitaryMatrixCoordinates
import ClassicalFPP.SectionFourUnitaryHighestDifferential

/-! Differential highest weights on a connected covering of a unitary pair. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
variable {p q : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))

/-- The differential of the determinant translation is subtracted on
both compact rows. This formulation also applies to half-integral weights. -/
def UnitaryCompactHighest (f : K → UnitaryMatrixLie p q) (u : ℝ)
    (τ : CompactType A) (w : UnitaryWeight p q) : Prop :=
  ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
    (∀ D, (∀ i j, i ≠ j → f D ((a₁) i) ((a₁) j) = 0) →
      (∀ i j, i ≠ j → f D ((a₂) i) ((a₂) j) = 0) →
      LinearMap.tensorComponent (tangentFunctional _ D) (τ.action.coact v) =
        ((∑ i, ((w.top i : ℂ) - u) * f D ((a₁) i) ((a₁) i)) +
        ∑ j, ((w.bottom j : ℂ) - u) * f D ((a₂) j) ((a₂) j)) • v) ∧
    ∀ D, (∀ i j, ¬ i < j → f D ((a₁) i) ((a₁) j) = 0) →
      (∀ i j, ¬ i < j → f D ((a₂) i) ((a₂) j) = 0) →
      LinearMap.tensorComponent (tangentFunctional _ D) (τ.action.coact v) = 0

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  (C : UnitaryMatrixCoordinates F)

theorem UnitaryMatrixCoordinates.compact_highest (hc : C.HasStandardCompactTypes)
    (w : UnitaryWeight p q) (hw : w.IsDominantIntegral) :
    UnitaryCompactHighest (p := p) (q := q) (fun D ↦ C.lie (P.inclusion D))
      0 (F.compactType w hw) w := by
  have h := unitaryCompact_highestVector_differential C.compact _ _ (hc.1 w hw)
  simpa only [UnitaryCompactHighest,C.inclusion,unitaryBlockDiagonal,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₂,
    Complex.ofReal_zero,sub_zero] using h

end ClassicalFPP
