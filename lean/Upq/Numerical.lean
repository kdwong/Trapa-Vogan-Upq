import Upq.TwoPositive
import Mathlib.Tactic.Module

/-! # The numerical factors in the interchange relation -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def numerical (J : Module.End ℂ V) (t : ℝ) := (t : ℂ) • (1 : Module.End ℂ V) + J

theorem numerical_apply (J : Module.End ℂ V) (t : ℝ) (x : V) :
    numerical J t x = (t:ℂ) • x + J x := rfl

@[simp] theorem numerical_one (J : Module.End ℂ V) : numerical J 1 = 1 + J := by
  rw [numerical,Complex.ofReal_one,one_smul]

theorem numerical_neg (J : Module.End ℂ V) (t : ℝ) (x : V) :
    numerical J (-t) x = -pencil J t x := by
  change numerical J (-t) x = -((t:ℂ) • x - J x)
  rw [numerical_apply,Complex.ofReal_neg,neg_smul,neg_sub,sub_eq_neg_add]

theorem numerical_injective {J : Module.End ℂ V} (hj : ∀ x, J (J x) = x) {t : ℝ}
    (ht : 1 < t) : Function.Injective (numerical J t) := by
  apply ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_ker,numerical_apply,add_comm,add_eq_zero_iff_eq_neg] at hx
  have he := hj x
  rw [hx,map_neg,map_smul,hx,smul_neg,neg_neg,smul_smul] at he
  have hh : ((t:ℂ) * t - 1) • x = 0 := by rw [sub_smul,one_smul,he,sub_self]
  have hn : (t:ℂ) * t - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (one_lt_mul_of_lt_of_le ht ht.le).ne')
  exact (smul_eq_zero.mp hh).resolve_left hn

theorem yang_baxter {X Y Z : Module.End ℂ V}
    (hxy : ∀ v, X (Y v) = Z (X v)) (hxz : ∀ v, X (Z v) = Y (X v))
    (hyz : ∀ v, Y (Z v) = Z (X v)) (hzy : ∀ v, Z (Y v) = Y (X v))
    (s t : ℝ) (v : V) :
    numerical X (s-t) (numerical Y s (numerical Z t v)) =
      numerical Z t (numerical Y s (numerical X (s-t) v)) := by
  simp only [numerical_apply,map_add,map_smul,hxy,hxz,hyz,hzy,Complex.ofReal_sub]
  module

end Upq.Hermitian
