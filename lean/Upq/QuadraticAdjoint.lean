import Upq.ExchangeIdentity

/-! # The adjoint identities for the entries of the auxiliary polynomial -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
variable {H : Sesqui V} (h : TensorPair.UnitAdjoint E sign H)
include h

theorem CB_adjoint (i j : Fin n) (v w : V) : H (CB E i j v) w = H v (CB E j i w) := by
  simp only [CB,LinearMap.sum_apply,Module.End.mul_apply,map_sum]
  apply sum_congr rfl
  intro a _
  rw [h,h]
  simp [sign]

theorem quad_adjoint (s : ℝ) (i j : Fin n) (v w : V) :
    H (quad E s i j v) w = H v (quad E s j i w) := by
  rw [quad_apply,quad_apply,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
    CB_adjoint h,map_sub,map_add]
  have hd : H (Axes.D E i j v) w = H v (Axes.D E j i w) := by
    rw [Axes.D,h,Axes.D]
    simp [sign]
  rw [map_smulₛₗ,LinearMap.smul_apply,hd]
  by_cases he : i = j
  · subst j
    simp
  · simp [he,Ne.symm he]

theorem column_adjoint (s : ℝ) (x y : Fin n → V) :
    (∑ i, H (∑ j, quad E s i j (x j)) (y i)) =
    ∑ j, H (x j) (∑ i, quad E s j i (y i)) := by
  simp only [map_sum,LinearMap.sum_apply,quad_adjoint h]
  rw [sum_comm]

end Upq
