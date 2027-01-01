import Upq.CartanPolar
import Upq.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The determinant of the two diagonal blocks of a Cartan element -/

noncomputable section
open ClassicalFPP Matrix Finset Real
namespace Upq.Cartan
variable {p q : ℕ}
local notation "J" => unitarySignatureMatrix p q
local notation "Mat" => UnitaryMatrixLie p q

/-- Forget the two off-diagonal blocks. Complex conjugation of the
second block does not affect the absolute value of the determinant. -/
def blocks (X : Mat) : Mat := (2:ℂ)⁻¹ • (X + J * X * J)

theorem rotate_commute (k : Rotation p q) : J * matrix k.val = matrix k.val * J := by
  let K := matrix k.val
  have hi : K * star K = 1 := mul_eq_one_comm.mp k.property
  have h : star K * J * K = J := k.val.property
  exact calc
    J * K = (K * star K) * (J * K) := by rw [hi,one_mul]
    _ = K * J := by rw [mul_assoc,← mul_assoc (star K),h]

theorem rotate_det (k : Rotation p q) : ‖(matrix k.val).det‖ = 1 := by
  have h := congrArg (fun X : Mat ↦ ‖X.det‖) k.property
  simp only [det_mul,star_eq_conjTranspose,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,sq,h]

def modulus (g : RealGroup p q) : ℝ := ‖(blocks (matrix g)).det‖

theorem modulus_rotation (k l : Rotation p q) (g : RealGroup p q) :
    modulus (k.val * g * l.val) = modulus g := by
  have h : blocks (matrix k.val * matrix g * matrix l.val) =
      matrix k.val * blocks (matrix g) * matrix l.val := by
    simp only [blocks,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
    rw [← mul_assoc,← mul_assoc,rotate_commute k]
    simp only [mul_assoc,← rotate_commute l]
  change ‖(blocks (matrix k.val * matrix g * matrix l.val)).det‖ = _
  rw [h,det_mul,det_mul,norm_mul,norm_mul,rotate_det,rotate_det,one_mul,mul_one]
  rfl

def shift (p q : ℕ) (t : Cartan (min p q)) : Fin (p+q) → ℂ :=
  fun i ↦ ((cosh (direction p q t (Sum.elim Fin.val Fin.val (finSumFinEquiv.symm i)))) : ℂ)

theorem blocks_boost (P : Polar p q) (t : Cartan (min p q)) :
    blocks (matrix (P.a t)) = diagonal (shift p q t) := by
  ext i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Index p q ≃ _).surjective j
  rw [blocks,UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal,
    Matrix.smul_apply,Matrix.add_apply,mul_diagonal,diagonal_mul,P.entry,diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq,shift,Equiv.symm_apply_apply,smul_eq_mul]
  cases i <;> cases j <;>
    simp [UnitarySection.row,boost] <;> split_ifs <;> ring

end Upq.Cartan
end
