import Upq.CartanBlocks
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum

/-! # A logarithm respecting the two definite blocks -/

noncomputable section
open ClassicalFPP Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Upq.Cartan
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q
local notation "Mat" => UnitaryMatrixLie p q

private theorem signature_star : star J = J := by
  rw [UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal]
  ext i j
  rw [star_eq_conjTranspose,conjTranspose_apply,diagonal_apply,diagonal_apply]
  split_ifs <;> simp_all

theorem signature_mul : J * J = 1 := by
  rw [CompactFactor.signature_diagonal,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  simp only [neg_mul_neg,SectionSix.rowSign]
  split <;> simp

open Complex in
/-- The argument is continuous on a finite spectrum, even when the
spectrum contains −1. The resulting skew logarithm commutes with J. -/
theorem rotation_log (k : Rotation p q) :
    ∃ X : Mat, Commute J X ∧ star X = -X ∧ NormedSpace.exp X = matrix k.val := by
  let K := matrix k.val
  have hK : K ∈ unitary Mat := ⟨k.property,mul_eq_one_comm.mp k.property⟩
  let u : unitary Mat := ⟨K,hK⟩
  have h : Commute K J := (show Commute J K from rotate_commute k).symm
  have h' : Commute (star K) J := by simpa only [signature_star] using h.star_star
  let X := cfc (ofReal ∘ arg : ℂ → ℂ) K
  have ha : IsSelfAdjoint X := IsSelfAdjoint.cfc_arg K
  refine ⟨I • X,((h.cfc h' (ofReal ∘ arg : ℂ → ℂ)).smul_left I).symm,?_,?_⟩
  · rw [star_smul,ha.star_eq,star_def,conj_I,neg_smul]
  change NormedSpace.exp (I • cfc (ofReal ∘ arg : ℂ → ℂ) (u.val : Mat)) = (u.val : Mat)
  have : ContinuousOn arg (spectrum ℂ (u.val : Mat)) := (matrix k.val).finite_spectrum.continuousOn _
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),← cfc_comp_smul ..,← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u.val : Mat)]
  refine cfc_congr fun z hz ↦ ?_
  have h1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hK hz
  have he : I * z.arg = log z :=
    Complex.ext (by simp [log_re,h1]) (by simp [log_im])
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero)
  simpa [← exp_eq_exp_ℂ,he] using Complex.exp_log hz'

end Upq.Cartan
end
