import AlgebraicFPP.BalancedTransitions
import AlgebraicFPP.BalancedEigenrow
import AlgebraicFPP.BalancedExponentGap

/-! Solvability on every invariant subspace at a boundary exponent. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]

variable {x : ι → ℝ} {i : ι} {a : ℝ}

theorem Boundary.injective (h : Boundary x i) (ha : a < x i) :
    Function.Injective (equation x a (x i)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  have hu : x i - a ≠ 0 := by linarith [h.half]
  have hd : 2 * x i - 1 ≠ 0 := by linarith [h.half]
  have e := row_column x v a (x i)
  rw [hv,map_zero,delta_at,zero_mul,zero_add,zero_sub] at e
  have ht : total v = 0 := by
    have he := (mul_eq_zero.mp e.symm).resolve_right (neg_ne_zero.mpr h.numerator_ne)
    exact (mul_eq_zero.mp he).resolve_left hu
  have hc (s : ℝ) (hs : equation x a s = equation x a (x i)) :
      triangular x (column x a s v) = s • column x a s v := by
    have e' := column_equation x v a s
    rw [hs,hv,ht,mul_zero,zero_smul,add_zero] at e'
    exact (sub_eq_zero.mp e').symm
  have hm := triangular_left_kernel x _ _ h.delta_ne (hc _ (equation_symm _ _ _))
  have he := column_difference x v a (x i)
  rw [hm,sub_zero] at he
  have hp : total (column x a (x i) v) = 0 := by
    rw [he,map_smul,ht,smul_zero]
  have hz := triangular_right_kernel x _ _ h.numerator_ne (hc _ rfl) hp
  rw [hz] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hd

/-- Restricted to any subspace stable under the product of the two
transitions, the equation has a unique solution. -/
theorem Boundary.solve (h : Boundary x i) (ha : a < x i)
    (S : Submodule ℝ (ι → ℝ)) (hs : ∀ u ∈ S, step x a u ∈ S)
    (b : ι → ℝ) (hb : b ∈ S) :
    ∃ v ∈ S, equation x a (x i) v = b := by
  let T := (equation x a (x i)).restrict (p := S) (q := S) (by
    intro u hu
    rw [equation_apply]
    exact S.sub_mem (S.smul_mem _ hu) (hs u hu))
  have ht : Function.Injective T :=
    fun _ _ e ↦ Subtype.ext (h.injective ha (congrArg Subtype.val e))
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp ht) ⟨b,hb⟩
  exact ⟨u,u.property,congrArg Subtype.val hu⟩

end BalancedTrace

end ClassicalFPP
