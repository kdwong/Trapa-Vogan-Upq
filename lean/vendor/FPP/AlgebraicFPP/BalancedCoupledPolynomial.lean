import AlgebraicFPP.BalancedTriangularProduct

/-! The spectral polynomial for the paired column, with multiplicities. -/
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

def pairedPolynomial (x : ι → ℝ) : ℝ[X] :=
  (∏ j, (X - C (-x j))) * (∏ j, (X - C (x j)))

/-- The additional zero of a longer source row is counted twice
here. It will be counted once in the trace of the whole block. -/
theorem paired_annihilates (x : ι → ℝ) (a : ℝ) :
    aeval (coupled x a) (pairedPolynomial x) = 0 := by
  let M := coupled x a
  let q : (V) →ₗ[ℝ] (D) := LinearMap.fst ℝ (D) (D) + LinearMap.snd ℝ (D) (D)
  have hq (w : V) : q (M w) = triangular x (q w) := coupled_sum x a w
  let S := LinearMap.ker q
  have hS (w : V) (hw : w ∈ S) : M w ∈ S := by
    change q w = 0 at hw
    change q (M w) = 0
    rw [hq,hw,map_zero]
  have hl (w : V) (i : ι) (h : ∀ j < i, q w j = 0) :
      q (M w) i = x i * q w i := by
    rw [hq]
    change x i * q w i - ∑ j with j < i, q w j = _
    rw [sum_eq_zero fun j hj ↦ h j (mem_filter.mp hj).2,sub_zero]
  have hu (w : V) (hw : w ∈ S) (i : ι) (h : ∀ j, i < j → w.1 j = 0) :
      (M w).1 i = -x i * w.1 i := by
    have h₀ : w.2 = -w.1 := eq_neg_of_add_eq_zero_left
      ((add_comm _ _).trans (show w.1 + w.2 = 0 from hw))
    have e : (M w).1 = w.1 - triangular x w.1 - (total w.1) • (1 : D) := by
      change (1-a) • w.1 - (total w.1) • (1 : D) + (triangular x w.2 - a • w.2) = _
      rw [h₀,map_neg,smul_neg]
      module
    have he : (∑ j ∈ univ.filter (fun j ↦ ¬ j < i), w.1 j) = w.1 i := by
      refine sum_eq_single i (fun j hj hji ↦ h j ?_) ?_
      · exact lt_of_le_of_ne (not_lt.mp (mem_filter.mp hj).2) hji.symm
      · simp
    have H := sum_filter_add_sum_filter_not univ (fun j ↦ j < i) w.1
    rw [he] at H
    rw [e]
    change w.1 i - (x i * w.1 i - ∑ j with j < i, w.1 j) - (∑ j, w.1 j) * 1 = _
    rw [← H]
    ring
  apply LinearMap.ext
  intro v
  rw [pairedPolynomial,map_mul,Module.End.mul_apply,LinearMap.zero_apply]
  let u := aeval M (∏ j, (X - C (x j))) v
  have h₁ : u ∈ S :=
    triangular_product M q x v ⊤ Submodule.mem_top
      (fun _ _ ↦ Submodule.mem_top) (fun w _ ↦ hl w)
  have h₂ : (aeval M (∏ j, (X - C (-x j))) u).1 = 0 :=
    triangular_product (ι := ιᵒᵈ) M (LinearMap.fst ℝ (D) (D)) (fun j ↦ -x j) u S h₁
      hS (fun w hw i h ↦ hu w hw i h)
  have h₃ : q (aeval M (∏ j, (X - C (-x j))) u) = 0 := by
    induction (∏ j, (X - C (-x j)) : ℝ[X]) using Polynomial.induction_on' with
    | add p r hp hr =>
      rw [map_add]
      change q (aeval M p u + aeval M r u) = 0
      rw [map_add,hp,hr,add_zero]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,
        Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
        Module.End.one_apply,map_smul]
      have hz : q ((M^n) u) = 0 := by
        induction n with
        | zero => rw [pow_zero,Module.End.one_apply]; exact h₁
        | succ n ih => rw [pow_succ',Module.End.mul_apply,hq,ih,map_zero]
      rw [hz,smul_zero]
  exact Prod.ext h₂ (by
    let w := aeval M (∏ j, (X - C (-x j))) u
    change w.1 + w.2 = (0 : D) at h₃
    change w.1 = 0 at h₂
    rw [h₂,zero_add] at h₃
    exact h₃)

end BalancedTrace

end ClassicalFPP
