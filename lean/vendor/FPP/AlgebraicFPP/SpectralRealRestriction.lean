import AlgebraicFPP.SpectralMappedContraction

/-! Restriction to real scalars in the trace and contraction identities. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I R : Type} [Fintype I] [DecidableEq I] [Ring R]

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
  [IsScalarTower ℝ ℂ Y] [SMulCommClass ℂ ℝ Y]

def forgetComplex (Y : Type) [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y]
    [IsScalarTower ℝ ℂ Y] [SMulCommClass ℂ ℝ Y] :
    Module.End ℂ Y →ₐ[ℝ] Module.End ℝ Y where
  toFun x := x.restrictScalars ℝ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem principalTrace_map {R' : Type} [Ring R'] [Algebra ℝ R] [Algebra ℝ R']
    (g : R →ₐ[ℝ] R') (M : Matrix I I R) (S : Finset I) (p : ℝ[X]) :
    principalTrace (M.map g) S p = g (principalTrace M S p) := by
  rw [principalTrace,principalTrace,aeval_map,map_sum]
  rfl

theorem trace_real (M : Matrix I I (Module.End ℂ Y)) (S : Finset I) (p : ℝ[X]) (v : Y) :
    principalTrace (M.map (forgetComplex Y)) S p v = principalTrace M S p v := by
  rw [principalTrace_map]
  rfl

theorem contraction_real (M : Matrix I I (Module.End ℂ Y)) (S T : Finset I)
    (p q : ℝ[X]) (v : Y) :
    contraction (M.map (forgetComplex Y)) S T p q v = contraction M S T p q v := by
  rw [contraction_map]
  rfl

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
