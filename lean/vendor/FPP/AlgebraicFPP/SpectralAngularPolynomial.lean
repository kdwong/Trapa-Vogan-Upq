import SharedGK.Modules.Basic
import AlgebraicFPP.SpectralPolynomialColumn
import AlgebraicFPP.BalancedRowBlock

/-! Polynomial evaluation, partial traces, and the product through the second row. -/
noncomputable section
open Finset Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace ClassicalFPP
namespace SpectralPolynomial
namespace MatrixUnit

variable {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℝ Y]
local notation "EndY" => Module.End ℝ Y
local notation "Mat" => Matrix I I (Module.End ℝ Y)
variable {n m : ℕ}
namespace Rows
variable (L : Rows I n m)
local notation "S" => L.src
local notation "T" => L.dst
open BalancedTrace
variable {L} {E P : Matrix I I (Module.End ℝ Y)} {t : Y →ₗ[ℝ] ℝ} {x : ℕ → ℝ} {v : Y} {a : ℝ}

theorem Angular.polynomial (h : L.Angular E x a t v) (he : Covariant E E)
    (hp : L.Compact E P) (p : ℝ[X]) :
    L.columnMap t v (aeval E p * P) =
      aeval (coupled (fun i : Fin n ↦ x i) a) p (L.columnMap t v P) := by
  induction p using Polynomial.induction_on' with
  | add p q hp' hq => rw [map_add,add_mul,map_add,hp',hq,map_add,LinearMap.add_apply]
  | monomial n' c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n' with
    | zero =>
      simp only [pow_zero,mul_one,aeval_C,Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc,one_mul,map_smul,LinearMap.smul_apply,Module.End.one_apply]
    | succ n' ih =>
      rw [pow_succ',mul_left_comm (C c),map_mul (aeval E) X,
        map_mul (aeval (coupled (fun i : Fin n ↦ x i) a)) X,aeval_X,aeval_X,mul_assoc,
        h.step ((compact_of (he.polynomial _) L).mul hp),ih,Module.End.mul_apply]

theorem Angular.initial (h : L.Angular E x a t v) (he : Covariant E E) (p : ℝ[X]) :
    L.columnMap t v (aeval E p) = aeval (coupled (fun i : Fin n ↦ x i) a) p (1,0) := by
  have h₁ := h.polynomial he (P := 1) (compact_of (by
    simpa only [map_one] using he.polynomial (1 : ℝ[X])) L) p
  rw [mul_one,columnMap_one h.normalize] at h₁
  exact h₁

theorem source_column (L : Rows I n m) (P : Mat) (t : Y →ₗ[ℝ] ℝ) (v : Y) :
    source (L.columnMap t v P) = t ((∑ i ∈ L.sources, P i i) v) := by
  rw [L.sum_src,LinearMap.sum_apply,map_sum]
  rfl

theorem Angular.trace (h : L.Angular E x a t v) (he : Covariant E E) (p : ℝ[X]) :
    t (principalTrace E L.sources p v) =
      angularTrace (fun i : Fin n ↦ x i) a p := by
  rw [principalTrace,← source_column,h.initial he,angularTrace_apply]

theorem projection_sum (L : Rows I n m) (P Q : Mat) :
    (∑ i ∈ L.sources, (P * MatrixUnit.project L.targets Q) i i) =
      ∑ i ∈ L.sources, ∑ j ∈ L.targets, P i j * Q j i := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply,project_apply,mul_ite,mul_zero,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]

theorem Angular.square (h : L.Angular E x a t v) (he : Covariant E E) (p : ℝ[X]) :
    t (contraction E L.sources L.targets p p v) =
      (rowBlock (fun i : Fin n ↦ x i) (fun i : Fin m ↦ x i) a).square p := by
  rw [contraction,← L.projection_sum,← source_column,
    h.polynomial he (compact_of (he.polynomial p) L).project,columnMap_project,h.initial he]
  rfl

end Rows

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
