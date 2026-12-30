import AlgebraicFPP.PieriCoefficient
import AlgebraicFPP.SpectralMatrixCovariance

/-! The compact and noncompact adjoints of an ambient matrix polynomial. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryPieri

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

open Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (s : I → ℂ)
local notation "Mat" => Matrix I I (Module.End ℂ V)

def SignedMatrix (A : Mat) : Prop :=
  ∀ i j x y, H (A i j x) y = (s i * s j) * H x (A j i y)

namespace SignedMatrix
variable {H s} {A B : Matrix I I (Module.End ℂ V)}

theorem add (ha : SignedMatrix H s A) (hb : SignedMatrix H s B) :
    SignedMatrix H s (A+B) := by
  intro i j x y
  simp only [Matrix.add_apply,LinearMap.add_apply,map_add,ha _ _ x,hb _ _ x,mul_add]

theorem mul (ha : SignedMatrix H s A) (hb : SignedMatrix H s B)
    (hs : ∀ i, s i * s i = 1) (hc : A*B = B*A) : SignedMatrix H s (A*B) := by
  intro i j x y
  conv_rhs => rw [hc]
  simp only [Matrix.mul_apply,LinearMap.sum_apply,Module.End.mul_apply,map_sum,mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ha i k,hb k j]
  have h : s i * s k * (s k * s j) = s i * s j := by
    rw [← mul_assoc,mul_assoc (s i),hs,mul_one]
  rw [← mul_assoc,h]

variable [Module ℝ V] [IsScalarTower ℝ ℂ V] [SMulCommClass ℂ ℝ V]

theorem scalar (hs : ∀ i, s i * s i = 1) (a : ℝ) :
    SignedMatrix H s (a • (1 : Mat)) := by
  intro i j x y
  by_cases e : i = j
  · subst j
    simp only [Matrix.smul_apply,Matrix.one_apply,if_pos rfl,LinearMap.smul_apply,
      Module.End.one_apply,hs,one_mul]
    have he (z : V) : a • z = (a : ℂ) • z :=
      (IsScalarTower.algebraMap_smul ℂ a z).symm
    rw [he,he,map_smulₛₗ,LinearMap.smul_apply,map_smul]
    simp
  simp [Matrix.one_apply,e,Ne.symm e]

theorem polynomial (ha : SignedMatrix H s A) (hs : ∀ i, s i * s i = 1) (p : ℝ[X]) :
    SignedMatrix H s (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add (aeval A) p q]; exact hp.add hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      rw [pow_zero,mul_one,aeval_C,Algebra.algebraMap_eq_smul_one]
      exact scalar hs _
    | succ n ih =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      refine ih.mul ha hs ?_
      have h := congrArg (aeval A) (mul_comm (C c * X^n) (X : ℝ[X]))
      rw [map_mul (aeval A) _ X,map_mul (aeval A) X,aeval_X] at h
      exact h

end SignedMatrix

end UnitaryPieri

end ClassicalFPP
