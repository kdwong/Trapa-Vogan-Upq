import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The highest coefficient of a quadratic interchange identity -/

noncomputable section
open LinearMap
namespace Upq.Angular
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def difference (S : Module.End ℂ V) (s : ℂ) (B C : Module.End ℂ V) (x : V) :=
  s • B (C x) + S (B (C x)) - (s • C (B x) + C (B (S x)))

namespace Difference
variable {S B C U T : Module.End ℂ V} {s : ℂ} {x : V}

theorem quadratic {q : ℂ} (hq : q ≠ 0)
    (h : ∀ k : ℕ, difference S s (B+(q*k) • U) (C+(q*k) • T) x = 0) :
    difference S s U T x = 0 := by
  apply smul_right_injective V (show (2:ℂ)*q^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hq))
  simp only [smul_zero]
  calc
    _ = difference S s (B+(q*(2:ℕ)) • U) (C+(q*(2:ℕ)) • T) x -
          (2:ℂ) • difference S s (B+(q*(1:ℕ)) • U) (C+(q*(1:ℕ)) • T) x +
          difference S s (B+(q*(0:ℕ)) • U) (C+(q*(0:ℕ)) • T) x := by
      simp only [difference,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
      push_cast
      module
    _ = _ := by rw [h,h,h,smul_zero,sub_zero,add_zero]

end Difference
end Upq.Angular
