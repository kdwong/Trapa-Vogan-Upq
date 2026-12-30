import AlgebraicFPP.Symplectic.FibreOrthogonality
import AlgebraicFPP.Symplectic.CommutingSection

/-! A product decomposition of a Levi realized by matrices
supported on the eigenspaces of a diagonal element. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x})
local notation "A" => Matrix I I ℂ
local notation "B" => Matrix J J ℂ

variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]

structure Realization (w : I → ℝ) where
  matrix : L →ₗ⁅ℂ⁆ A
  inj : Function.Injective matrix
  support : ∀ X : L, Supported w (matrix X)
  onto : ∀ U : A, Supported w U → ∃ Y : L, matrix Y = U

namespace Realization
variable {L} (D : Realization L w)

def project : L →ₗ⁅ℂ⁆ B where
  toFun Y := restrict e (D.matrix Y)
  map_add' X Y := by
    rw [map_add]
    rfl
  map_smul' z X := by
    rw [map_smul]
    rfl
  map_lie' {X Y} := by
    rw [D.matrix.map_lie,Ring.lie_def,Ring.lie_def]
    change restrict e (D.matrix X * D.matrix Y) - restrict e (D.matrix Y * D.matrix X) = _
    rw [restrict_mul e _ _ (D.support X),restrict_mul e _ _ (D.support Y)]

def liftMatrix (U : B) : L := (D.onto _ (extend_inside e U).supported).choose

theorem lift_matrix (U : B) : D.matrix (D.liftMatrix e U) = includeMatrix e U :=
  (D.onto _ (extend_inside e U).supported).choose_spec

def inclusion : B →ₗ⁅ℂ⁆ L where
  toFun := D.liftMatrix e
  map_add' X Y := by
    apply D.inj
    rw [map_add,lift_matrix,lift_matrix,lift_matrix,map_add]
  map_smul' z X := by
    apply D.inj
    rw [map_smul,lift_matrix,lift_matrix,map_smul,RingHom.id_apply]
  map_lie' {X Y} := by
    apply D.inj
    rw [D.matrix.map_lie,lift_matrix,lift_matrix,lift_matrix,(includeMatrix e).map_lie]

theorem matrix_inclusion (U : B) : D.matrix (D.inclusion e U) = extend e U :=
  D.lift_matrix e U

theorem project_inclusion (U : B) : D.project e (D.inclusion e U) = U := by
  change restrict e (D.matrix (D.inclusion e U)) = U
  rw [matrix_inclusion,restrict_extend]

theorem commuting (U : B) (Y : L) (h : D.project e Y = 0) :
    ⁅D.inclusion e U,Y⁆ = 0 := by
  apply D.inj
  rw [D.matrix.map_lie,matrix_inclusion,map_zero]
  exact orthogonal e (extend_inside e U) (D.support Y) h

def product : (B × (D.project e).ker) ≃ₗ⁅ℂ⁆ L :=
  productOfSection (D.project e) (D.inclusion e) (D.project_inclusion e) (D.commuting e)

theorem product_first (X : L) :
    ((D.product e).symm X).1 = restrict e (D.matrix X) := rfl

theorem product_zero (U : B) : D.product e (U,0) = D.inclusion e U :=
  productOfSection_axis (D.project e) (D.inclusion e) (D.project_inclusion e) (D.commuting e) U

theorem product_single [DecidableEq I] [DecidableEq J] (i j : J) :
    D.matrix (D.product e (single i j 1,0)) = single (e i).val (e j).val 1 := by
  rw [product_zero,matrix_inclusion,extend_single]

end Realization

end ClassicalFPP.PolarRestriction.Fibre
