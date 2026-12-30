import Upq.ExchangeScalar
import Mathlib.Tactic.Module

/-! # A rank-one exchange on a subspace with only levels zero and one -/

noncomputable section
open LinearMap
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V}

theorem scalar_regular_one {d : ℕ} {t h : ℝ} (he : h = 1+d/2) (ht : 0 < t+h) :
    scalar d 1 t = 1-(2*h)/(t+h) := by
  rw [scalar_succ,scalar_zero,Nat.cast_zero,zero_add,one_mul]
  rw [show t+d/2+1 = t+h by linarith,div_eq_iff ht.ne',sub_mul,one_mul,
    div_mul_cancel₀ _ ht.ne']
  linarith

theorem Space.quadratic_exchange {t h : ℝ} (he : h = 1 + (diff γ i j:ℝ)/2)
    (ht : 0 < t+h)
    (hx : L.casimir γ i j (L.casimir γ i j x) = ((2*h:ℝ):ℂ) • L.casimir γ i j x) :
    L.exchange γ i j t x = x - ((t+h:ℝ):ℂ)⁻¹ • L.casimir γ i j x := by
  have h₁ : (level (diff γ i j) 1:ℝ) = 2*h := by
    rw [he,level]
    push_cast
    ring
  have hn : ((2*h:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [he]; positivity)
  let v := L.casimir γ i j x
  have e := L.exchange_apply γ i j 1 t v (by rw [h₁]; exact hx)
  have f := L.exchange_apply γ i j 0 t (((2*h:ℝ):ℂ) • x - v) (by
    rw [map_sub,map_smul,show L.casimir γ i j v = ((2*h:ℝ):ℂ) • v from hx]
    simp [level,v])
  rw [map_sub,map_smul,e,scalar_zero,Complex.ofReal_one,one_smul,scalar_regular_one he ht] at f
  apply smul_right_injective _ hn
  dsimp only
  rw [sub_eq_iff_eq_add.mp f]
  change _ = _ • (x - _ • v)
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,div_eq_mul_inv]
  module

end Upq.Angular
