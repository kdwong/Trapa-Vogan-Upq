import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisReal
import AlgebraicFPP.UnitaryAxisExpansion
import AlgebraicFPP.SpectralRealRestriction
import AlgebraicFPP.SpectralTraceSymmetry

/-! Complex linearity of the shifted entries and compact invariance of their partial traces. -/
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
variable [Module ℝ Y] [IsScalarTower ℝ ℂ Y] [SMulCommClass ℂ ℝ Y]
open Polynomial Finset
local notation "EndY" => Module.End ℂ Y

def complexAxes : Matrix J J (Module.End ℂ Y) := fun i j ↦ ρ (Q.axisUnit i j)

def complexShift : Matrix J J (Module.End ℂ Y) :=
  Q.complexAxes ρ + (-axisShift p q) • 1

theorem real_shifted : Q.shiftedAction ρ = (Q.complexShift ρ).map (forgetComplex Y) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [shiftedAction,complexShift,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,map_add,map_smul]
  split <;> simp only [map_one,map_zero] <;> rfl

theorem covariance_complex (hd : d.IsValid) : Covariant (Q.complexAxes ρ) (Q.complexShift ρ) := by
  have hc : Covariant (Q.complexAxes ρ) (Q.complexAxes ρ) := by
    intro i j k l
    have he := ρ.map_lie (Q.axisUnit i j) (Q.axisUnit k l)
    rw [Q.axis_bracket hd,map_sub,Ring.lie_def] at he
    unfold complexAxes SpectralPolynomial.MatrixUnit.comm
    simp only [eq_comm (a := l) (b := i)] at he
    split_ifs at he ⊢ <;> (try simp only [map_zero] at he) <;> exact he.symm
  have hs := scalar_covariant (Q.complexAxes ρ) (-axisShift p q)
  rw [Algebra.algebraMap_eq_smul_one] at hs
  exact hc.add hs

theorem trace_compact (hd : d.IsValid) (x : Q.levi) (hx : ∃ T, Q.leviPair.inclusion T = x)
    (r : Bool) (k : Fin d.length) (s : Bool) (P' : ℝ[X]) :
    let b := principalTrace (Q.complexShift ρ) ((d.axisDecomposition r).rowSet k s) P'
    ρ x.val * b = b * ρ x.val := by
  intro b
  rw [Q.axis_expansion hd x.val]
  simp only [map_sum,map_smul,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases he : Q.inAxes x.val i j = 0
  · rw [he,zero_smul,zero_mul,mul_zero]
  obtain ⟨hk,hr⟩ := Q.compact_inAxes hd x hx _ _ he
  rw [smul_mul_assoc,mul_smul_comm]
  apply congrArg (fun y : Module.End ℂ Y ↦ Q.inAxes x.val i j • y)
  refine (Q.covariance_complex ρ hd).trace_commutes _ _ i j ?_
  simp only [Decomposition.mem_row,axisDecomposition,hk,hr]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
