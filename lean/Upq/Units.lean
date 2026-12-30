import AlgebraicFPP.UnitaryGeneratorAdjoint
import AlgebraicFPP.UnitarySignatureFixed
import Upq.TensorAdjoint
import Upq.Distance

/-! # The matrix units for the real form U(p,q) -/

noncomputable section
open ClassicalFPP Matrix
namespace Upq

attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ}

def sign : Index p q → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

theorem sign_real (i : Index p q) : star (sign i) = sign i := by cases i <;> simp [sign]

theorem sign_sq (i : Index p q) : sign i * sign i = 1 := by cases i <;> simp [sign]

def unitMatrix (i j : Index p q) : UnitaryMatrixLie p q :=
  Matrix.single (finSumFinEquiv i) (finSumFinEquiv j) 1

theorem matrix_units_of_action {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : UnitaryMatrixLie p q →ₗ⁅ℂ⁆ Module.End ℂ V) :
    TensorPair.MatrixUnits (fun i j ↦ L (unitMatrix i j)) := by
  intro i k l j x
  have h := congrArg (fun T : Module.End ℂ V ↦ T x)
    (L.map_lie (unitMatrix i k) (unitMatrix l j))
  rw [unitMatrix,unitMatrix,Matrix.lie_single_single,LieRing.of_associative_ring_bracket,
    map_sub] at h
  simp only [Equiv.apply_eq_iff_eq,eq_comm (a := j) (b := i),one_mul] at h
  split_ifs at * <;> simpa only [unitMatrix,map_zero,LinearMap.sub_apply,Module.End.mul_apply,
    LinearMap.zero_apply] using h.symm

namespace UnitaryPair
variable (G : UnitaryPair p q) (T : Representations.{0} G.pair)

def units (i j : Index p q) : Module.End ℂ T.V :=
  T.action (G.coords.generatorUnit (finSumFinEquiv i) (finSumFinEquiv j))

theorem matrix_units : TensorPair.MatrixUnits (G.units T) :=
  matrix_units_of_action (G.coords.matrixAction T)

theorem units_adjoint (H : G.Form T) : TensorPair.UnitAdjoint (G.units T) sign H.toForm := by
  intro i j x y
  have hs (a : Index p q) :
      UnitaryMatrixCoordinates.rowSign p q (finSumFinEquiv a) = sign a := by
    cases a <;> simp [UnitaryMatrixCoordinates.rowSign,UnitarySection.row,sign]
  rw [map_smul,smul_eq_mul]
  simpa only [hs] using! G.coords.generator_adjoint H (finSumFinEquiv i) (finSumFinEquiv j) x y

end UnitaryPair

namespace Datum
variable (D : Datum)

/-- The action of Eᵢⱼ on the algebraic Harish–Chandra module. -/
abbrev unitAction := D.G.units D.X

theorem matrix_units : TensorPair.MatrixUnits D.unitAction :=
  D.G.matrix_units D.X

theorem unit_adjoint : TensorPair.UnitAdjoint D.unitAction sign D.H.toForm :=
  D.G.units_adjoint D.X D.H

end Datum
end Upq
