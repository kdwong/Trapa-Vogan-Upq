import ClassicalFPP.SectionFiveQuaternionicCompactDefining
import ClassicalFPP.SectionFourCompactLeviPointConjugation

/-! The original real involution on a quaternionic compact factor at complex points. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

variable (r : ℕ)
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] K
local notation "γ" => CoordinateConjugation.complexification K

/-- On the defining matrix of a compact quaternionic factor, the original
real involution is inverse conjugate transpose. -/
theorem quaternionicCompactPointUnit_conjugation
    (k : WithConv (B →ₐ[ℂ] ℂ)) :
    let U := Matrix.GeneralLinearGroup.map k.ofConv.toRingHom
      (quaternionicCompactUniversal r)
    let V := Matrix.GeneralLinearGroup.map ((γ).point k).ofConv.toRingHom
      (quaternionicCompactUniversal r)
    V.val = (U⁻¹).val.conjTranspose := by
  intro U V
  have he : (quaternionicCompactComplexMatrix r).map ((γ).point k).ofConv =
      ((quaternionicCompactComplexMatrix r).map k.ofConv).map conj := by
    ext i j
    change conj (k.ofConv ((γ).equiv
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicCompactGenericMatrix r i j))) =
      conj (k.ofConv ((1 : ℂ) ⊗ₜ[ℝ] quaternionicCompactGenericMatrix r i j))
    rw [CoordinateConjugation.complexification_tmul, map_one]
  rw [quaternionicCompactComplexMatrix_inverse,
    scalarCompactInverseMatrix_map,
    scalarCompactInverseMatrix_map] at he
  have hc := congrArg (fun X ↦ (scalarSymplecticCayley X).toBlocks₁₁) he
  rw [scalarCompactInverseMatrix_cayley,
    scalarCompactInverseMatrix_conjugate_upper] at hc
  simpa only [scalarSymplecticLeviMatrix,
    Matrix.toBlocks_fromBlocks₁₁] using hc

end ClassicalFPP.SectionFive
