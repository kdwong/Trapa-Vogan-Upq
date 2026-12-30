import AlgebraicFPP.BalancedPairedValues
import AlgebraicFPP.BalancedCoupledResolvent

/-! The angular trace of a divided difference in the spectral polynomial. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]
local notation "D" => ι → ℝ
local notation "V" => (ι → ℝ) × (ι → ℝ)
open Polynomial

open SpectralPolynomial

/-- The trace on the chosen row of a compact block. -/
def angularTrace (x : ι → ℝ) (a : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  coefficient (coupled x a) (1,0) source

theorem angularTrace_apply (x : ι → ℝ) (a : ℝ) (p : ℝ[X]) :
    angularTrace x a p = source (aeval (coupled x a) p (1,0)) := rfl

theorem angularTrace_divided (x : ι → ℝ) (a s : ℝ) :
    (2*s-1) * angularTrace x a (divided s (pairedPolynomial x)) =
      (s-a) * ((pairedPolynomial x).eval s - (pairedPolynomial x).eval (s-1)) := by
  let p := pairedPolynomial x
  let f := fun z : ℝ ↦ (2*z-1) * angularTrace x a (divided z p)
  let g := fun z : ℝ ↦ (z-a) * (p.eval z - p.eval (z-1))
  have hf : Continuous f := (show Continuous (fun z : ℝ ↦ 2*z-1) by fun_prop).mul
    (continuous_divided (angularTrace x a) p)
  have hg : Continuous g := by
    have he : Continuous (fun z ↦ p.eval z) := p.continuous
    exact (continuous_id.sub continuous_const).mul
      (he.sub (he.comp (continuous_id.sub continuous_const)))
  suffices f = g from congrFun this s
  apply paired_cancel x hf hg
  intro z
  have h := divided_apply (coupled x a) (pairedPolynomial x) z (1,0)
  rw [paired_annihilates,LinearMap.zero_apply,sub_zero] at h
  have e := coupled_resolvent_trace h
  unfold f g p
  rw [angularTrace_apply]
  rw [paired_value] at e
  rw [paired_value,paired_predecessor]
  linear_combination (-1 : ℝ)^Fintype.card ι * e

theorem angularTrace_mul (x : ι → ℝ) (a : ℝ) (p : ℝ[X]) :
    angularTrace x a (pairedPolynomial x * p) = 0 := by
  rw [angularTrace_apply,map_mul,paired_annihilates,zero_mul,LinearMap.zero_apply,map_zero]

end BalancedTrace

end ClassicalFPP
