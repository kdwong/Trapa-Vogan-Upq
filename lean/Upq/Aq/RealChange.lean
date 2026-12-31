import Upq.Aq.RealOrder
import Mathlib.Algebra.Lie.Matrix

/-! # Inner change of matrix coordinates and the enveloping centre -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

open Matrix ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "Mat" => UnitaryMatrixLie p q
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ

namespace Axial
variable (a : Axial p q h) (e : AllSlots q h ≃ Fin (p+q))

def columns : Mat := of fun i j ↦ a.vector (e.symm j) i
def rows : Mat := of fun i j ↦ a.dual (e.symm i) j

theorem dual_coordinates : a.rows e * a.columns e = 1 := by
  ext i j
  change a.dual (e.symm i) ⬝ᵥ a.vector (e.symm j) = (1 : Mat) i j
  simp only [a.dual_vector,Equiv.apply_eq_iff_eq,one_apply]

def changeBasis : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ :=
  ⟨a.columns e,a.rows e,mul_eq_one_comm.mp (dual_coordinates a e),dual_coordinates a e⟩

def conjugate : Mat →ₗ⁅ℂ⁆ Mat :=
  (Matrix.lieConj (a.changeBasis e).val (a.changeBasis e).invertible).toLieHom

theorem conjugate_apply (X : Mat) : a.conjugate e X = a.columns e * X * a.rows e := by
  change Matrix.lieConj _ _ X = _
  rw [Matrix.lieConj_apply,← Matrix.coe_units_inv]
  rfl

theorem conjugate_unit (i j : AllSlots q h) :
    a.conjugate e (Matrix.single (e i) (e j) 1) = a.matrix i j := by
  rw [a.conjugate_apply]
  ext k l
  rw [Matrix.mul_apply,sum_eq_single (e j)]
  · simp [mul_single_apply_same,columns,rows,matrix,vecMulVec_apply]
  · intro b _ hb
    rw [mul_single_apply_of_ne _ _ _ _ _ hb,zero_mul]
  simp

open private ClassicalFPP.RationalCoinduction.enveloping_lift_comp
  from ClassicalFPP.RationalCoinductionPartialEvaluation in
/-- The isotropic basis preserves the action of each central element. -/
theorem conjugate_center {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : Mat →ₗ⁅ℂ⁆ Module.End ℂ V) (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ Mat)) :
    lift (d.comp (a.conjugate e)) z.val = lift d z.val := by
  rw [ClassicalFPP.RationalCoinduction.enveloping_lift_comp,AlgHom.comp_apply,matrixInner_envelopingCenter_fixed _ (a.changeBasis e) _
    (a.conjugate_apply e)]

end Axial


end Upq.Aq.Pf.Isotropic
end
