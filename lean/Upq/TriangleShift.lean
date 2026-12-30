import Upq.ColumnFactorization
import Upq.Triangles

/-! # The diagonal contributions of the defining representation -/

noncomputable section
open Finset
namespace Upq.Angular.Order
variable {n : ℕ} (A : Order n)

theorem sum_earlier (i : Fin n) (x : ℂ) :
    (∑ j, if A.earlier j i then x else 0) = ((A.σ.symm i).val : ℂ) * x := by
  have he : univ.filter (fun j ↦ j < A.σ.symm i) = Iio (A.σ.symm i) := by ext; simp
  rw [← Equiv.sum_comp A.σ]
  simp only [earlier,Equiv.symm_apply_apply,← sum_filter,he,sum_const,Fin.card_Iio,nsmul_eq_mul]

theorem sum_later (i : Fin n) (x : ℂ) :
    (∑ j, if A.earlier i j then x else 0) = ((n : ℂ)-1-(A.σ.symm i).val) * x := by
  have he : univ.filter (fun j ↦ A.σ.symm i < j) = Ioi (A.σ.symm i) := by ext; simp
  rw [← Equiv.sum_comp A.σ]
  simp only [earlier,Equiv.symm_apply_apply,← sum_filter,he,sum_const,Fin.card_Ioi,nsmul_eq_mul]
  have hi := (A.σ.symm i).isLt
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]

theorem hol_shift (i : Fin n) (p : ℕ) (z : ℝ) :
    ((offset p n - z : ℝ) : ℂ) - p + Axes.hol A.γ A.ν A.σ p i + (A.σ.symm i).val =
      ((A.row i).u : ℂ) - z := by
  unfold offset Axes.hol γ ν Row.γ Row.radius Row.diameter rho
  push_cast
  ring

theorem anti_shift (i : Fin n) (p : ℕ) (z : ℝ) :
    ((offset p n - z : ℝ) : ℂ) + Axes.anti A.γ A.ν A.σ p i + (n - 1 - ((A.σ.symm i).val : ℂ)) =
      ((A.row i).v : ℂ) - z := by
  unfold offset Axes.anti γ ν Row.γ Row.radius Row.diameter rho
  push_cast
  ring

end Upq.Angular.Order
