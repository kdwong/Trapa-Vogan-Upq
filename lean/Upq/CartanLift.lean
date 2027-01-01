import Upq.CartanMinors

/-! # The metaplectic factor and the square root of the determinant -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}

/-- For the coefficient conjugate-linear in the translated vector
the complex-linear block is diag(A,conj D). -/
def Lift (g : RealGroup p q) (z : ℂ) : Prop :=
  z^2 * (upperDet g * conj (lowerDet g)) = 1

namespace Lift
variable {g : RealGroup p q} {z : ℂ} (h : Lift g z)
include h

theorem norm : ‖z‖ = vacuumNorm g := by
  have he := congrArg (fun t : ℂ ↦ ‖t‖) h
  simp only [norm_mul,norm_pow,RCLike.norm_conj,norm_one,← blocks_det] at he
  rw [vacuumNorm,← eq_inv_of_mul_eq_one_left he,Real.sqrt_sq (norm_nonneg _)]

theorem square : (z * upperDet g)^2 = (matrix g).det := by
  calc
    _ = (z^2 * (upperDet g * conj (lowerDet g))) * (matrix g).det := by
      rw [mul_pow,sq (upperDet g),mul_assoc,mul_assoc,← upper_lower]
    _ = _ := by rw [show z^2 * _ = 1 from h,one_mul]

theorem character (a : ℤ) : ‖(z * upperDet g)^a‖ = 1 := by
  have he : ‖z * upperDet g‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow,h.square,det_norm,one_pow]
  rw [norm_zpow,he,_root_.one_zpow]

end Lift

end Upq.Cartan
end
