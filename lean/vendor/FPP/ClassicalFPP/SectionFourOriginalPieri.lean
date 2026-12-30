import ClassicalFPP.SectionFourOriginalPieriDifferential
import ClassicalFPP.SectionFourSymplecticNeighbors

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

/-- The quoted general tensor-product multiplicity input, formulated
for the original rational compact representations. This is a proposition,
not a new axiom. It is not asserted here to follow from the earlier
matrix-only formulation of that input. Both Pieri applications below
use this one general statement. -/
def OriginalRationalTensorOccurrenceStatement (n : ℕ) : Prop :=
  ∀ (δ η : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : RationalRepresentation (compactSymplecticCoordinateAlgebra (n + 1)) W)
    (μ ν : Fin (n + 1) → ℤ),
    Antitone μ → Antitone ν →
      (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
        (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))) →
      (originalNativeCompactWeightData (n + 1)).IsHighestWeight η
        (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) →
      ∀ w : W, MatrixWeightRootConditions (originalCompactMatrixAction (n + 1) d) μ ν w →
        η.Occurs (compactPieriTensorCoaction δ d)

variable {n : ℕ}
local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalNativeSymplecticMatrixCoordinates (n + 1)
local notation "A₀" => compactSymplecticCoordinateAlgebra (n + 1)
local instance : Module.Free ℂ (ℂ ⊗[ℝ] A₀) := Module.Free.of_divisionRing ℂ _
local instance : Module.Flat ℂ (ℂ ⊗[ℝ] A₀) := Module.Flat.of_free

/-- The raised horizontal strip is an occurrence in the ORIGINAL
first noncompact level, relative to the quoted multiplicity theorem. -/
theorem original_raisedPair_neighbor
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (δ η : CompactType A₀) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (raisedPair μ i j))
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun k ↦ (μ k : ℂ))))
    (hη : (D).IsHighestWeight η
      (originalNativeCompactWeight (n + 1) (fun k ↦ (raisedPair μ i j k : ℂ)))) :
    (D).IsNeighbor δ η := by
  letI := (P).adjoint
  obtain ⟨d, ⟨f, hf⟩, _⟩ :=
    exists_symplecticNativeUpperCoaction (C) (D) (compactCoordinateAlgebraicPointsSeparate (n + 1))
  have hact := originalUpperCoaction_matrixAction (n + 1) d f hf
  have hw : MatrixWeightRootConditions (originalCompactMatrixAction (n + 1) d)
      μ (raisedPair μ i j) (symmetricRoot i j) := by
    rw [hact]
    exact raisedPair_symmetric_pieri_conditions μ hμ i j hij hstrip hdom
  have hocc := hPRV δ η d μ (raisedPair μ i j) hμ hdom hδ hη (symmetricRoot i j) hw
  have hinj : Function.Injective f.toLinearMap := by
    rw [hf]
    exact symplecticNativeUpper_injective (C) (D)
  exact isNeighbor_of_noncompact_injection (D) d f hinj δ η hocc

/-- The lowered horizontal strip is the corresponding ORIGINAL
contragredient first-level occurrence. -/
theorem original_loweredPair_neighbor
    (hPRV : OriginalRationalTensorOccurrenceStatement n)
    (δ η : CompactType A₀) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (loweredPair μ i j))
    (hδ : (D).IsHighestWeight δ (originalNativeCompactWeight (n + 1) (fun k ↦ (μ k : ℂ))))
    (hη : (D).IsHighestWeight η
      (originalNativeCompactWeight (n + 1) (fun k ↦ (loweredPair μ i j k : ℂ)))) :
    (D).IsNeighbor δ η := by
  letI := (P).adjoint
  obtain ⟨d, ⟨f, hf⟩, _⟩ :=
    exists_symplecticNativeLowerCoaction (C) (D) (compactCoordinateAlgebraicPointsSeparate (n + 1))
  have hact := originalLowerCoaction_matrixAction (n + 1) d f hf
  have hw : MatrixWeightRootConditions (originalCompactMatrixAction (n + 1) d)
      μ (loweredPair μ i j) (symmetricRoot i j) := by
    rw [hact]
    simpa only [MatrixWeightRootConditions, DualSymmetricPieriConditions,
      dualSymmetricMatrixLieHom_apply] using
      loweredPair_symmetric_pieri_conditions μ hμ i j hij hstrip hdom
  have hocc := hPRV δ η d μ (loweredPair μ i j) hμ hdom hδ hη (symmetricRoot i j) hw
  have hinj : Function.Injective f.toLinearMap := by
    rw [hf]
    exact symplecticNativeLower_injective (C) (D)
  exact isNeighbor_of_noncompact_injection (D) d f hinj δ η hocc

end ClassicalFPP.SectionFour
