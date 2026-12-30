import ClassicalFPP.SectionFiveQuaternionicFactorPointConjugation
import ClassicalFPP.SectionFiveQuaternionicProductPointBlocks
import ClassicalFPP.SectionFourProductRealConjugation

/-! Conjugation of the original quaternionic compact product at complex points. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix WithConv ClassicalFPP.SectionFour Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra p
local notation "A₂" => quaternionicCompactCoordinateAlgebra q
local notation "A" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] A
local notation "γ" => CoordinateConjugation.complexification A
local notation "E" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)

/-- The two symplectic blocks of the conjugated original compact product
point are the inverse conjugate transposes of the defining blocks. -/
theorem quaternionicCompactProductPoints_conjugation_blocks
    (k : WithConv (B →ₐ[ℂ] ℂ)) :
    let k₁ := toConv (k.ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom)
    let k₂ := toConv (k.ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom)
    let U₁ := Matrix.GeneralLinearGroup.map k₁.ofConv.toRingHom
      (quaternionicCompactUniversal p)
    let U₂ := Matrix.GeneralLinearGroup.map k₂.ofConv.toRingHom
      (quaternionicCompactUniversal q)
    E (quaternionicCompactProductPoints p q ((γ).point k)).val =
      Matrix.fromBlocks
        (toSymplecticBlocks p ℂ (U₁⁻¹).val.conjTranspose) 0 0
        (toSymplecticBlocks q ℂ (U₂⁻¹).val.conjTranspose) := by
  intro k₁ k₂ U₁ U₂
  have h₁ := coordinatePoint_pull_conjugation (productCoordinateInl A₁ A₂)
    (CoordinateConjugation.complexification A₁) (γ)
    (productCoordinateInl_conjugation A₁ A₂) k
  have h₂ := coordinatePoint_pull_conjugation (productCoordinateInr A₁ A₂)
    (CoordinateConjugation.complexification A₂) (γ)
    (productCoordinateInr_conjugation A₁ A₂) k
  have hp := quaternionicCompactPointUnit_conjugation p k₁
  have hq := quaternionicCompactPointUnit_conjugation q k₂
  have hb := quaternionicCompactProductPoints_blocks p q ((γ).point k)
  change E (quaternionicCompactProductPoints p q ((γ).point k)).val =
    Matrix.fromBlocks
      (toSymplecticBlocks p ℂ ((quaternionicCompactUniversal p).val.map
        (((γ).point k).ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom))) 0 0
      (toSymplecticBlocks q ℂ ((quaternionicCompactUniversal q).val.map
        (((γ).point k).ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom))) at hb
  have h₁' := congrArg WithConv.ofConv h₁
  have h₂' := congrArg WithConv.ofConv h₂
  change ((CoordinateConjugation.complexification A₁).point k₁).ofConv =
    ((γ).point k).ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom at h₁'
  change ((CoordinateConjugation.complexification A₂).point k₂).ofConv =
    ((γ).point k).ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom at h₂'
  rw [← h₁', ← h₂'] at hb
  change (quaternionicCompactUniversal p).val.map
    ((CoordinateConjugation.complexification A₁).point k₁).ofConv =
      (U₁⁻¹).val.conjTranspose at hp
  change (quaternionicCompactUniversal q).val.map
    ((CoordinateConjugation.complexification A₂).point k₂).ofConv =
      (U₂⁻¹).val.conjTranspose at hq
  rw [hp, hq] at hb
  exact hb

end ClassicalFPP.SectionFive
