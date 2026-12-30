import Upq.HighestMass

/-! # The elementary product in the two triangular inverse equations -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {γ : Weight n} {A : Order n} {w : L.Bundle}

theorem smaller_successor (i : Fin n) : Iio i.succ = Iic i.castSucc := by
  ext j
  simp [Fin.lt_def,Fin.le_def]

theorem none_smaller : Iio (0 : Fin (n+1)) = ∅ := by ext; simp

theorem inverse_sum (f : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Iio i, f j * ∏ k ∈ Iio j, (1 - f k)) = 1 - ∏ k ∈ Iio i, (1 - f k) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => simp [none_smaller]
    | succ i ih =>
      rw [smaller_successor,Iic_eq_cons_Iio,sum_cons,prod_cons,ih]
      ring

def entry (a : Fin n → ℤ) (z : ℝ) (i : Fin n) : ℝ :=
  (z - a i)⁻¹ * ∏ k ∈ Iio i, (1 - (z - a k)⁻¹)

theorem triangular_eq {a : Fin n → ℤ} {z : ℝ} (i : Fin n) (hz : z ≠ (a i : ℝ)) :
    ((z : ℂ) - a i) * (entry a z i : ℂ) + ∑ j ∈ Iio i, (entry a z j : ℂ) = 1 := by
  have h : (z - a i) * (entry a z i) + ∑ j ∈ Iio i, entry a z j = 1 := by
    simp only [entry,inverse_sum (fun j ↦ (z - a j)⁻¹) i,
      ← mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hz),one_mul]
    ring
  exact_mod_cast h

namespace Space

def triangularVector (L : Space n) (a : Fin n → ℤ) (z : ℝ) : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ (entry a z i : ℂ) • L.component i

theorem triangular_component (a : Fin n → ℤ) (z : ℝ) (w : L.Bundle) (i : Fin n) :
    L.component i (L.triangularVector a z w) = (entry a z i : ℂ) • L.component i w := rfl

end Space
end Upq.Angular
