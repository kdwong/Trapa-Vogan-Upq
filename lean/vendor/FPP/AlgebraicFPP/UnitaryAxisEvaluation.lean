import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisStrict
import AlgebraicFPP.UnitaryDefiniteEvaluation

/-! Infinitesimal angular character and ordinary evaluation after inflation. -/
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
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (v : Y) (f : Y →ₗ[ℂ] ℂ)
open SpectralPolynomial.MatrixUnit

def axisTwist : Q.levi →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ Q.radical).comp
    (Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le)).toLinearMap

theorem axisTwist_unit (hd : d.IsValid) (a b : J) (h : a.1 = b.1) :
    Q.axisTwist (Q.unitInLevi a b h) =
      if a = b then 2 * (d.rhoRadical a.1 : ℂ) else 0 := Q.axis_radical hd _ _ _

/-- The evaluation is on the coinduced module. Only its values on
the compact character line and on the triangular Lie action are specified. -/
structure AxisEvaluation : Prop where
  normalize : f v = 1
  compact : ∀ x : Q.levi, (∃ T, Q.leviPair.inclusion T = x) →
    ρ x.val v = (d.angularTrace 0 (C.lie x.val) + Q.axisTwist x) • v
  triangular : ∀ (x : Q.levi) (y : Q.borel), y.val = x.val → ∀ w,
    f (ρ x.val w) = (Q.inducingDifferential y + Q.axisTwist x) * f w

variable [Module ℝ Y] [IsScalarTower ℝ ℂ Y]

def axisAction : Matrix J J (Module.End ℝ Y) :=
  fun i j ↦ (ρ (Q.axisUnit i j)).restrictScalars ℝ

def shiftedAction : Matrix J J (Module.End ℝ Y) :=
  Q.axisAction ρ + (-axisShift p q) • 1

theorem axis_covariant (hd : d.IsValid) : Covariant (Q.axisAction ρ) (Q.axisAction ρ) := by
  intro i j k l
  have he := ρ.map_lie (Q.axisUnit i j) (Q.axisUnit k l)
  rw [Q.axis_bracket hd,map_sub,Ring.lie_def] at he
  have hh := congrArg (fun x : Module.End ℂ Y ↦ x.restrictScalars ℝ) he.symm
  by_cases hj : j = k <;> by_cases hl : i = l <;>
    simp only [hj,hl,show (l = i) = (i = l) from propext eq_comm, if_true, if_false,map_zero] at hh ⊢ <;>
    exact hh

theorem shifted_covariant (hd : d.IsValid) :
    Covariant (Q.shiftedAction ρ) (Q.shiftedAction ρ) := by
  have h := scalar_covariant (Q.axisAction ρ) (-axisShift p q)
  rw [Algebra.algebraMap_eq_smul_one] at h
  have hu : Covariant (Q.axisAction ρ) (Q.shiftedAction ρ) := (Q.axis_covariant ρ hd).add h
  intro i j k l
  rw [← hu i j k l]
  have hc (u : Module.End ℝ Y) :
      comm (Q.shiftedAction ρ i j) u = comm (Q.axisAction ρ i j) u := by
    simp only [shiftedAction,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,SpectralPolynomial.MatrixUnit.comm,
      add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    split <;> simp <;> abel
  exact hc _

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
