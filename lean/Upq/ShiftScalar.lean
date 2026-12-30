import Upq.ExchangeScalar
import Mathlib.Tactic.Ring

/-! # Tensoring a root string with the larger of its two coordinates -/

namespace Upq.Angular
open Finset

theorem shifted_level_factor (g m : ℕ) {t : ℝ} (ht : 0 < t+g/2+1) :
    scalar (g+1) m (t-1/2) * (t-g/2-1) =
      scalar g (m+1) t * (t+g/2+(m+1)) := by
  induction m with
  | zero =>
    simp only [scalar_zero,scalar_succ,Nat.cast_zero,zero_add,one_mul]
    rw [div_mul_cancel₀ _ ht.ne']
  | succ m ih =>
    rw [scalar_succ,scalar_succ g (m+1),mul_assoc _ (_ / _) (t+_+_)]
    have hn : 0 < t+(g:ℝ)/2+((m:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm : 0 < t+(g:ℝ)/2+(((m+1:ℕ):ℝ)+1) := by push_cast; linarith
    rw [div_mul_cancel₀ _ hm.ne',mul_right_comm _ (_ / _),ih,mul_assoc]
    congr 1
    push_cast
    rw [show t-1/2+((g:ℝ)+1)/2+(m+1) = t+g/2+(m+1) by ring,
      mul_div_cancel₀ _ hn.ne']
    ring

end Upq.Angular
