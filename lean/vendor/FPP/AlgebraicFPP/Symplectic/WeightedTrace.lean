import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! A linear character of a matrix algebra with block-constant weights. -/

noncomputable section
open Matrix
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace ClassicalFPP.PolarRestriction

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [Fintype I] (W : I → ℂ)
local notation "M" => Matrix I I ℂ

def weightedTrace : M →ₗ[ℂ] ℂ where
  toFun U := ∑ i, W i * U i i
  map_add' U V := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' z U := by
    simp only [Matrix.smul_apply, smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem weightedTrace_mul (U V : M) (h : ∀ i j, U i j ≠ 0 → W i = W j) :
    weightedTrace W (U * V) = weightedTrace W (V * U) := by
  change (∑ i, W i * (U * V) i i) = ∑ i, W i * (V * U) i i
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : U i j = 0
  · simp [hij]
  rw [h i j hij,mul_comm (U i j)]

theorem weightedTrace_bracket (U V : M) (h : ∀ i j, U i j ≠ 0 → W i = W j) :
    weightedTrace W ⁅U,V⁆ = 0 := by
  rw [Ring.lie_def,map_sub,weightedTrace_mul W U V h,sub_self]

theorem weightedTrace_single [DecidableEq I] (i j : I) :
    weightedTrace W (single i j 1) = if i = j then W i else 0 := by
  change (∑ k, W k * single i j (1 : ℂ) k k) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases h : i = j <;> simp [single_apply,h,eq_comm]
  · intro k _ hk
    simp [single_apply,hk,hk.symm]

end ClassicalFPP.PolarRestriction
