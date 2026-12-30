import ClassicalFPP.SectionFiveQuaternionicProductPointConjugation

/-! The original real involution and inverse defining matrix of the compact product. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix WithConv ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "A₁" => quaternionicCompactCoordinateAlgebra p
local notation "A₂" => quaternionicCompactCoordinateAlgebra q
local notation "A" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] A
local notation "γ" => CoordinateConjugation.complexification A
local notation "E" => quaternionicCompactBlockCoordinates (Fin p) (Fin q)
local notation "M" => quaternionicCompactProductPoints p q
local notation "H" => (doubledRealForm
  (Matrix.diagonal (signaturePlaneSign (Fin p) (Fin q)))).map (algebraMap ℝ ℂ)

/-- Every original compact product point commutes with the signature matrix. -/
theorem quaternionicCompactProductPoints_commutes_signature
    (k : WithConv (B →ₐ[ℂ] ℂ)) :
    H * (M k).val = (M k).val * H := by
  apply (quaternionicCompactBlockCoordinates (Fin p) (Fin q)).injective
  rw [map_mul, map_mul, quaternionicCompactBlockCoordinates_signature,
    quaternionicCompactProductPoints_blocks]
  simp [Matrix.fromBlocks_multiply]

/-- The original coordinate involution acts on the defining product matrix
by conjugate transpose of its inverse. -/
theorem quaternionicCompactProductPoints_conjugation
    (k : WithConv (B →ₐ[ℂ] ℂ)) :
    (M ((γ).point k)).val = (M k⁻¹).val.conjTranspose := by
  let k₁ := toConv (k.ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom)
  let k₂ := toConv (k.ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom)
  let U₁ := Matrix.GeneralLinearGroup.map k₁.ofConv.toRingHom
    (quaternionicCompactUniversal p)
  let U₂ := Matrix.GeneralLinearGroup.map k₂.ofConv.toRingHom
    (quaternionicCompactUniversal q)
  let X := E (M k).val
  let Y := E (M k⁻¹).val
  let W := Matrix.fromBlocks
    (toSymplecticBlocks p ℂ (U₁⁻¹).val) 0 0
    (toSymplecticBlocks q ℂ (U₂⁻¹).val)
  have hx : X = Matrix.fromBlocks
      (toSymplecticBlocks p ℂ U₁.val) 0 0
      (toSymplecticBlocks q ℂ U₂.val) :=
    quaternionicCompactProductPoints_blocks p q k
  have h₁ : toSymplecticBlocks p ℂ (U₁⁻¹).val *
      toSymplecticBlocks p ℂ U₁.val = 1 := by
    rw [← map_mul]
    simpa only [map_one] using congrArg (toSymplecticBlocks p ℂ) U₁.inv_mul
  have h₂ : toSymplecticBlocks q ℂ (U₂⁻¹).val *
      toSymplecticBlocks q ℂ U₂.val = 1 := by
    rw [← map_mul]
    simpa only [map_one] using congrArg (toSymplecticBlocks q ℂ) U₂.inv_mul
  have hwx : W * X = 1 := by
    rw [hx]
    change Matrix.fromBlocks
      (toSymplecticBlocks p ℂ (U₁⁻¹).val) 0 0
      (toSymplecticBlocks q ℂ (U₂⁻¹).val) *
        Matrix.fromBlocks (toSymplecticBlocks p ℂ U₁.val) 0 0
          (toSymplecticBlocks q ℂ U₂.val) = 1
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, h₁, h₂, add_zero]
    exact Matrix.fromBlocks_one
  have hyx : Y * X = 1 := by
    change E (M k⁻¹).val * E (M k).val = 1
    rw [← map_mul]
    have h := congrArg Subtype.val
      ((map_mul M k⁻¹ k).symm.trans
        ((congrArg M (inv_mul_cancel k)).trans (map_one M)))
    change E (M k⁻¹ * M k).val = 1
    rw [h]
    simpa using (map_one E)
  have hxy : X * Y = 1 := by
    change E (M k).val * E (M k⁻¹).val = 1
    rw [← map_mul]
    have h := congrArg Subtype.val
      ((map_mul M k k⁻¹).symm.trans
        ((congrArg M (mul_inv_cancel k)).trans (map_one M)))
    change E (M k * M k⁻¹).val = 1
    rw [h]
    simpa using (map_one E)
  have hwy : W = Y := by
    calc
      W = W * 1 := (mul_one W).symm
      _ = W * (X * Y) := by rw [hxy]
      _ = (W * X) * Y := by rw [mul_assoc]
      _ = Y := by rw [hwx, one_mul]
  have hγ := quaternionicCompactProductPoints_conjugation_blocks p q k
  change E (M ((γ).point k)).val = Matrix.fromBlocks
      (toSymplecticBlocks p ℂ (U₁⁻¹).val.conjTranspose) 0 0
      (toSymplecticBlocks q ℂ (U₂⁻¹).val.conjTranspose) at hγ
  have hW : W.conjTranspose = Matrix.fromBlocks
      (toSymplecticBlocks p ℂ (U₁⁻¹).val.conjTranspose) 0 0
      (toSymplecticBlocks q ℂ (U₂⁻¹).val.conjTranspose) := by
    simp [W, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_reindex,
      toSymplecticBlocks]
  apply (quaternionicCompactBlockCoordinates (Fin p) (Fin q)).injective
  rw [hγ, ← hW, hwy]
  rfl

end ClassicalFPP.SectionFive
