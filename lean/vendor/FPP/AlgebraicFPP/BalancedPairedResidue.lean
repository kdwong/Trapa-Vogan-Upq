import AlgebraicFPP.BalancedPairedTrace
import AlgebraicFPP.BalancedCoupledValue
import AlgebraicFPP.SpectralAnnihilator

/-! The polynomial selecting a moving exponent and its angular value. -/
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

variable {x : ι → ℝ} {a : ℝ} {i : ι}

def residue (x : ι → ℝ) (i : ι) : ℝ[X] :=
  SpectralPolynomial.divided (x i) (pairedPolynomial x)

theorem paired_root (x : ι → ℝ) (i : ι) : (pairedPolynomial x).eval (x i) = 0 := by
  rw [paired_value,delta_at,zero_mul,mul_zero]

theorem residue_eq (x : ι → ℝ) (i : ι) :
    (X - C (x i)) * residue x i = pairedPolynomial x :=
  SpectralPolynomial.left_eval _ _ (paired_root x i)

theorem residue_trace (x : ι → ℝ) (a : ℝ) (i : ι) :
    (2*x i-1) * angularTrace x a (residue x i) =
      (x i-a) * (-(pairedPolynomial x).eval (x i-1)) := by
  rw [residue,angularTrace_divided,paired_root,zero_sub]

theorem Boundary.predecessor_ne (h : Boundary x i) :
    (pairedPolynomial x).eval (x i-1) ≠ 0 := by
  rw [paired_predecessor]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero h.numerator_ne h.delta_ne)

theorem Boundary.residue_ne (h : Boundary x i) (ha : a < x i) :
    angularTrace x a (residue x i) ≠ 0 := by
  intro e
  have hz := residue_trace x a i
  rw [e,mul_zero] at hz
  exact mul_ne_zero (sub_ne_zero.mpr ha.ne') (neg_ne_zero.mpr h.predecessor_ne) hz.symm

theorem angularTrace_residue (x : ι → ℝ) (i : ι) (a : ℝ) (p : ℝ[X]) :
    angularTrace x a (residue x i * p) = p.eval (x i) * angularTrace x a (residue x i) := by
  refine SpectralPolynomial.value_of_annihilator (fun q ↦ ?_) p
  rw [residue_eq,angularTrace_mul]

/-- Multiplicity of the selected root affects neither the assertion
nor the polynomial used in this expression. -/
theorem Boundary.strict_local (h : Boundary x i) (ha : 0 ≤ a) (ha' : a < x i)
    (p : ℝ[X]) (hp : p.eval (x i) ≠ 0) :
    let F := aeval (coupled x a) (residue x i * p)
    0 < source (F (target (F (1,0)))) := by
  have he : aeval (coupled x a) ((X-C (x i)) * (residue x i * p)) = 0 := by
    rw [← mul_assoc,residue_eq,map_mul,paired_annihilates,zero_mul]
  obtain ⟨hl,hr⟩ := SpectralPolynomial.eigen_of_annihilator _ he
  refine h.coupled_value ha ha' _ hl hr ?_
  change angularTrace x a (residue x i * p) ≠ 0
  rw [angularTrace_residue]
  exact mul_ne_zero hp (h.residue_ne ha')

end BalancedTrace

end ClassicalFPP
