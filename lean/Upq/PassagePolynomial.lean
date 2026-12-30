import Upq.PassageSign
import Mathlib.Tactic.Module

/-! # The quadratic polynomial for two successive triangular equations -/

noncomputable section
open LinearMap
namespace Upq.Hermitian
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {D E K : Module.End ℂ V}

def passagePoly (D E : Module.End ℂ V) (r : ℝ) :=
  ((r:ℂ) • (1 : Module.End ℂ V) + E) * ((r:ℂ) • (1 : Module.End ℂ V) - D)

theorem passage_apply (D E : Module.End ℂ V) (r : ℝ) (v : V) :
    passagePoly D E r v = (r:ℂ) • ((r:ℂ) • v - D v) + E ((r:ℂ) • v - D v) := rfl

theorem passage_expand (h : D = E+K) (r : ℝ) (v : V) :
    passagePoly D E r v = (r:ℂ)^2 • v - (r:ℂ) • K v - E (D v) := by
  rw [passage_apply,map_sub,map_smul,h,LinearMap.add_apply]
  module

/-- The denominator at a shifted radius in (56). -/
theorem passage_denominator (h : D = E+K) (r s : ℝ) (v : V) :
    passagePoly D E r v + ((2*r+s : ℝ):ℂ) • (K v + (s:ℂ) • v) =
    ((r+s : ℝ):ℂ) • (((r+s : ℝ):ℂ) • v + D v) -
      E (((r+s : ℝ):ℂ) • v + D v) := by
  rw [passage_expand h,map_add,map_smul,h,LinearMap.add_apply]
  push_cast
  module

theorem passage_equation (h : D = E+K) {r : ℝ} {x y z : V}
    (h₁ : (r:ℂ) • y - E y = (r:ℂ) • x - D x)
    (h₂ : (r:ℂ) • z + D z = (r:ℂ) • y + E y) :
    passagePoly D E r z + ((2*r : ℝ):ℂ) • K z = passagePoly D E r x := by
  have he := passage_denominator h r 0 z
  rw [add_zero,Complex.ofReal_zero,zero_smul,add_zero,add_zero] at he
  rw [he,h₂,passage_apply,← h₁,map_add,map_sub,map_smul]
  module

end Upq.Hermitian
