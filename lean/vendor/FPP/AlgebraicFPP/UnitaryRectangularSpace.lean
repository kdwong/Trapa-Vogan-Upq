import AlgebraicFPP.InvariantExtension
import Mathlib.Data.Matrix.Basis

/-! The complexified compact algebra and its invariant complement for a unitary group. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

/-- The two diagonal blocks of the matrix algebra, indexed by the
fibres of a function with values in the set of two elements. -/
def compact (s : I → Bool) : LieSubalgebra ℂ (M) where
  carrier := {X | ∀ i j, s i ≠ s j → X i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j h := by rw [Matrix.add_apply,hX i j h,hY i j h,add_zero]
  smul_mem' c X hX i j h := by rw [Matrix.smul_apply,hX i j h,smul_zero]
  lie_mem' {X Y} hX hY i j h := by
    have aux (U V : M) (hu : ∀ i j, s i ≠ s j → U i j = 0)
        (hv : ∀ i j, s i ≠ s j → V i j = 0) : (U*V) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases he : s i = s k
      · rw [hv k j (he ▸ h),mul_zero]
      rw [hu i k he,zero_mul]
    rw [Ring.lie_def,Matrix.sub_apply,aux X Y hX hY,aux Y X hY hX,sub_zero]

/-- The two rectangular off-diagonal blocks. -/
def tangent (s : I → Bool) : Submodule ℂ (M) where
  carrier := {X | ∀ i j, s i = s j → X i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {X Y} hX hY i j h := by rw [Matrix.add_apply,hX i j h,hY i j h,add_zero]
  smul_mem' c X hX i j h := by rw [Matrix.smul_apply,hX i j h,smul_zero]

theorem single_compact (i j : I) (h : s i = s j) (c : ℂ) :
    single i j c ∈ compact s := by
  intro k l hkl
  by_cases hi : i = k
  · subst k
    have hj : j ≠ l := fun e ↦ hkl (e ▸ h)
    simp [Matrix.single_apply,hj]
  simp [Matrix.single_apply,hi]

theorem single_tangent (i j : I) (h : s i ≠ s j) (c : ℂ) :
    single i j c ∈ tangent s := by
  intro k l hkl
  by_cases hi : i = k
  · subst k
    have hj : j ≠ l := fun e ↦ h (hkl.trans (congrArg s e.symm))
    simp [Matrix.single_apply,hj]
  simp [Matrix.single_apply,hi]

theorem tangent_mul {X Y : M} (hx : X ∈ tangent s) (hy : Y ∈ tangent s) :
    X * Y ∈ compact s := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : s i = s k
  · rw [hx i k hk,zero_mul]
  have hkj : s k = s j := by
    revert h hk
    cases s i <;> cases s j <;> cases s k <;> decide
  rw [hy k j hkj,mul_zero]

theorem tangent_stable (Y : compact s) (X : M) (hx : X ∈ tangent s) :
    ⁅(compact s).incl Y,X⁆ ∈ tangent s := by
  intro i j h
  change ⁅Y.val,X⁆ i j = 0
  rw [Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : s i = s k
  · rw [hx i k hk,hx k j (hk.symm.trans h),zero_mul,mul_zero,sub_zero]
  rw [Y.property i k hk,Y.property k j (fun e ↦ hk (h.trans e.symm)),zero_mul,mul_zero,sub_zero]

end UnitarySection

end ClassicalFPP
