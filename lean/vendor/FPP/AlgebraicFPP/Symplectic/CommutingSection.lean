import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Lie.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel

/-! A Lie algebra section commuting with the kernel of its projection. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000

namespace ClassicalFPP.PolarRestriction

variable {L M : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  (p : L →ₗ⁅ℂ⁆ M) (j : M →ₗ⁅ℂ⁆ L)
  (hj : ∀ x, p (j x) = x)
  (hc : ∀ x y, p y = 0 → ⁅j x,y⁆ = 0)

def productOfSection (hj : ∀ x, p (j x) = x)
    (hc : ∀ x y, p y = 0 → ⁅j x,y⁆ = 0) :
    (M × p.ker) ≃ₗ⁅ℂ⁆ L where
  toFun X := j X.1 + X.2.val
  invFun x := (p x,⟨x - j (p x),show p (x - j (p x)) = 0 by rw [map_sub,hj,sub_self]⟩)
  left_inv X := by
    have h : p X.2.val = 0 := X.2.property
    have he : p (j X.1 + X.2.val) = X.1 := by rw [map_add,hj,h,add_zero]
    refine Prod.ext he (Subtype.ext ?_)
    change j X.1 + X.2.val - j (p (j X.1 + X.2.val)) = X.2.val
    rw [he,add_sub_cancel_left]
  right_inv x := by
    change j (p x) + (x - j (p x)) = x
    abel
  map_add' X Y := by
    change j (X.1 + Y.1) + (X.2.val + Y.2.val) =
      (j X.1 + X.2.val) + (j Y.1 + Y.2.val)
    rw [map_add,add_add_add_comm]
  map_smul' c X := by
    change j (c • X.1) + c • X.2.val = c • (j X.1 + X.2.val)
    rw [map_smul,smul_add]
  map_lie' {X Y} := by
    change j ⁅X.1,Y.1⁆ + ⁅X.2.val,Y.2.val⁆ = ⁅j X.1 + X.2.val,j Y.1 + Y.2.val⁆
    have he : ⁅X.2.val,j Y.1⁆ = 0 := by
      rw [← lie_skew,hc Y.1 X.2.val X.2.property,neg_zero]
    rw [j.map_lie,add_lie,lie_add,lie_add,hc X.1 Y.2.val Y.2.property,he,add_zero,zero_add]

include hj hc in
theorem productOfSection_first (x : L) :
    ((productOfSection p j hj hc).symm x).1 = p x := rfl

include hj hc in
theorem productOfSection_axis (x : M) : productOfSection p j hj hc (x,0) = j x :=
  add_zero _

end ClassicalFPP.PolarRestriction
