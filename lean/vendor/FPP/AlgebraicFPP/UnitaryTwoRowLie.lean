import ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-! The commuting matrix Lie algebras of the compact rows. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p q : ℕ)
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
local notation "I" => Fin (p+q)
local notation "i₁" => fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)
local notation "i₂" => fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q)

open private ClassicalFPP.SectionFour.unitaryBlockDiagonal_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

private def rowsLinear : ((M[p]) × (M[q])) →ₗ[ℂ] UnitaryMatrixLie p q where
  toFun x := unitaryBlockDiagonal x.1 x.2
  map_add' x y := by
    change unitaryBlockDiagonal (x.1 + y.1) (x.2 + y.2) = _
    ext i j
    simp only [unitaryBlockDiagonal,submatrix_apply,Matrix.add_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
  map_smul' c x := by
    change unitaryBlockDiagonal (c • x.1) (c • x.2) = c • unitaryBlockDiagonal x.1 x.2
    ext i j
    simp only [unitaryBlockDiagonal,submatrix_apply,Matrix.smul_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

def rowsLie : ((M[p]) × (M[q])) →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  { rowsLinear p q with
    map_lie' := by
      intro x y
      have hm (a b : (M[p]) × (M[q])) :
          rowsLinear p q (a*b) = rowsLinear p q a * rowsLinear p q b :=
        (ClassicalFPP.SectionFour.unitaryBlockDiagonal_mul a.1 b.1 a.2 b.2).symm
      change rowsLinear p q ⁅x,y⁆ = ⁅rowsLinear p q x,rowsLinear p q y⁆
      rw [Ring.lie_def,Ring.lie_def,map_sub,hm,hm] }

def leftBlock : (M[p]) →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  (rowsLie p q).comp (LieHom.inl ℂ (M[p]) (M[q]))

def rightBlock : (M[q]) →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  (rowsLie p q).comp (LieHom.inr ℂ (M[p]) (M[q]))

theorem blocks_add (X : M[p]) (Y : M[q]) :
    leftBlock p q X + rightBlock p q Y = unitaryBlockDiagonal X Y := by
  change rowsLie p q (X,0) + rowsLie p q (0,Y) = _
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

theorem blocks_commute (X : M[p]) (Y : M[q]) :
    ⁅leftBlock p q X,rightBlock p q Y⁆ = 0 := by
  change ⁅rowsLie p q (X,0),rowsLie p q (0,Y)⁆ = _
  rw [← (rowsLie p q).map_lie]
  have h : ⁅(X,(0 : M[q])),((0 : M[p]),Y)⁆ = 0 := by
    apply Prod.ext
    · change ⁅X,(0 : M[p])⁆ = 0
      rw [lie_zero]
    · change ⁅(0 : M[q]),Y⁆ = 0
      rw [zero_lie]
  rw [h,map_zero]

end UnitarySection

end ClassicalFPP
