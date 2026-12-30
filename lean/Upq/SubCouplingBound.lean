import Upq.SubCoupling

/-! # The lower bound for the remaining contraction -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace Space
variable (M) (e : Fin n → Fin m)
variable {e} {h : ℝ}
variable {w : (M.contragredient.subrank e).Bundle}

theorem subCoupling_square (x : (M.contragredient.subrank e).Bundle) :
    M.subCoupling e n (M.subCoupling e n x) =
      (n:ℂ) • M.subCoupling e n x := by
  rw [subCoupling_apply,cap_subCoupling,Complex.ofReal_natCast,sub_self,zero_smul,
    map_zero,sub_zero]

theorem subCoupling_sub (h : ℝ) (x : (M.contragredient.subrank e).Bundle) :
    M.subCoupling e h x =
      ((h-(n:ℝ):ℝ):ℂ) • x + M.subCoupling e n x := by
  rw [subCoupling_apply,subCoupling_apply,Complex.ofReal_sub,sub_smul]
  abel

variable {M} (he : Function.Injective e) (hm : M.Rational)
variable (hb : B.Presents D) (hp : Opposition.positive D)
variable (hw : w ∈ (M.contragredient.subrank e).defining.weight B.γ)
include he hm hb hp hw

theorem subCoupling_at_rank :
    0 ≤ (⟪B.H (M.contragredient.subrank e).defining w,M.subCoupling e n w⟫_ℂ).re := by
  by_cases hn : 0 < n
  · have hx := hp B hb _ (hm.contragredient.subrank he).defining _
      (subCoupling_weight he hm hw n)
    rw [subCoupling_H he hm,subCoupling_inner,subCoupling_square,inner_smul_right,
      ← Complex.ofReal_natCast,Complex.re_ofReal_mul] at hx
    exact nonneg_of_mul_nonneg_right hx (by exact_mod_cast hn)
  have hz : w = 0 := by
    apply (M.contragredient.subrank e).bundle_ext
    intro i
    exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
  rw [hz,map_zero,inner_zero_left,Complex.zero_re]

theorem subCoupling_bound (h : ℝ) :
    (h-n) * (⟪B.H (M.contragredient.subrank e).defining w,w⟫_ℂ).re ≤
      (⟪B.H (M.contragredient.subrank e).defining w,M.subCoupling e h w⟫_ℂ).re := by
  rw [subCoupling_sub,inner_add_right,inner_smul_right,Complex.add_re,Complex.re_ofReal_mul]
  exact le_add_of_nonneg_right (subCoupling_at_rank he hm hb hp hw)

end Space
end Upq.Angular
