import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiniteMiddle
import AlgebraicFPP.UnitaryLoweringEntries

/-! All matrix units in the definite bases of the ordinary blocks. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitarySection UnitaryBlockDatum UnitaryRows
local notation "J" => d.DefiniteAxis

/-- Matrix unit expressed in the split basis. -/
def axisMatrix (u v : J) : M :=
  vecMulVec (d.axisColumn Q.order u) (d.axisDual Q.order v)

def axisUnit (u v : J) : g := Q.splitCoordinates.symm (Q.axisMatrix u v)

theorem split_axis (u v : J) :
    Q.splitCoordinates (Q.axisUnit u v) = Q.axisMatrix u v :=
  Q.splitCoordinates.apply_symm_apply _

theorem axis_mul (hd : d.IsValid) (u v w z : J) :
    Q.axisMatrix u v * Q.axisMatrix w z =
      if v = w then Q.axisMatrix u z else 0 := by
  rw [axisMatrix,axisMatrix,vecMulVec_mul_vecMulVec,d.axis_dual_dot Q.order hd,vecMulVec_smul]
  split <;> simp [axisMatrix]

theorem axis_bracket (hd : d.IsValid) (u v w z : J) :
    ⁅Q.axisUnit u v,Q.axisUnit w z⁆ =
      (if v = w then Q.axisUnit u z else 0) - (if z = u then Q.axisUnit w v else 0) := by
  apply (show Function.Injective (fun z : g ↦ Q.splitCoordinates z) from
    Q.splitCoordinates.injective)
  dsimp only
  rw [LieEquiv.map_lie,Q.split_axis,Q.split_axis,Ring.lie_def,Q.axis_mul hd,Q.axis_mul hd,map_sub]
  split_ifs <;> simp only [Q.split_axis,map_zero]

theorem axis_off (u v : J) (i j : I)
    (he : (Q.order i).1 ≠ u.1 ∨ (Q.order j).1 ≠ v.1) :
    Q.axisMatrix u v i j = 0 := by
  change d.axisColumn Q.order u i * d.axisDual Q.order v j = 0
  rcases he with h|h
  · rw [d.column_support Q.order _ _ h,zero_mul]
  rw [axisDual,Pi.smul_apply,d.column_support Q.order _ _ h,smul_zero,mul_zero]

theorem axis_support (u v : J) (i j : I)
    (hne : C.lie (Q.axisUnit u v) i j ≠ 0) :
    d.coordinateBlock i = u.1 ∧ d.coordinateBlock j = v.1 := by
  have h := (Q.split_support (fun a b ↦ a ≠ u.1 ∨ b ≠ v.1) (Q.axisUnit u v)).mpr
    (by rw [Q.split_axis]; exact Q.axis_off u v)
  exact ⟨Classical.byContradiction (fun e ↦ hne (h i j (.inl e))),
    Classical.byContradiction (fun e ↦ hne (h i j (.inr e)))⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
