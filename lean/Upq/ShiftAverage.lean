import Upq.ShiftScalar

/-! # The two exchange eigenvalues after a half-integral shift -/

namespace Upq.Angular

theorem shifted_average (g m : ℕ) {t : ℝ} (ht : 0 < t+g/2+1) :
    ((g:ℂ)+m+2) * (scalar (g+1) (m+1) (t-1/2) : ℂ) +
      ((m:ℂ)+1) * scalar (g+1) m (t-1/2) =
    ((g:ℂ)+2*m+3) * scalar g (m+1) t := by
  have hn : 0 < t+(g:ℝ)/2+(m+1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  suffices ((g:ℝ)+m+2) * scalar (g+1) (m+1) (t-1/2) +
      ((m:ℝ)+1) * scalar (g+1) m (t-1/2) =
      ((g:ℝ)+2*m+3) * scalar g (m+1) t by exact_mod_cast this
  rw [scalar_succ, Nat.cast_add,Nat.cast_one,
    show t-1/2+((g:ℝ)+1)/2+(m+1) = t+g/2+(m+1) by ring]
  apply mul_right_cancel₀ hn.ne'
  rw [add_mul,mul_assoc _ (_ * _),mul_assoc _ (_ / _),div_mul_cancel₀ _ hn.ne',
    mul_assoc ((g:ℝ)+2*m+3),← shifted_level_factor g m ht]
  ring

end Upq.Angular
