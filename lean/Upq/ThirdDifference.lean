import Upq.SecondDifference

/-! # The highest coefficient for opposite displacements -/

noncomputable section
open LinearMap
namespace Upq.Angular.Difference
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {S B C U T : Module.End ℂ V} {s : ℂ} {x : V}

set_option maxHeartbeats 600000 in
theorem cubic
    (h : ∀ k : ℕ, difference S (s+2*k) (B+((2:ℂ)*k) • U) (C-((2:ℂ)*k) • T) x = 0) :
    U (T x) = T (U x) := by
  let f (k : ℕ) := difference S (s+2*k) (B+((2:ℂ)*k) • U) (C-((2:ℂ)*k) • T) x
  have hz : ∀ k, f k = 0 := h
  have he : (-48:ℂ) • (U (T x) - T (U x)) =
      f 3 - (3:ℂ) • f 2 + (3:ℂ) • f 1 - f 0 := by
    simp only [f,difference,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_smul,map_sub]
    push_cast
    module
  simp only [hz,smul_zero,sub_zero,add_zero] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

end Upq.Angular.Difference
