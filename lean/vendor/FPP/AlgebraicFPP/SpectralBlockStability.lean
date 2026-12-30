import AlgebraicFPP.SpectralBlockRestriction

/-! Stability of the initial conditions under the intervening matrix algebra. -/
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

theorem comm_apply (x y : EndY) (v : Y) :
    comm x y v = x (y v) - y (x v) := rfl

namespace Cut

variable {J : Cut I} {E : Matrix I I (Module.End ℝ Y)} {t : ℝ[X] →ₗ[ℝ] ℝ} {v : Y}

theorem Initial.unit (h : J.Initial E t v) (he : Covariant E E)
    {a b : I} (ha : a ∈ J.axes) (hb : b ∈ J.axes) :
    J.Initial E t (E a b v) := by
  constructor
  · intro p k hk hk' j hj
    have e := DFunLike.congr_fun (he.polynomial p a b k j) v
    rw [comm_apply,h.low p k hk hk' j hj,map_zero,if_neg (show b ≠ k from
      fun h' ↦ hk (h' ▸ hb)),zero_sub,zero_sub,LinearMap.neg_apply] at e
    split_ifs at e <;> simp [h.low p k hk hk' b hb] at e <;> exact e
  · intro i hi k hk
    have hka : k ≠ a := fun e ↦ disjoint_left.mp J.disjoint ha (e ▸ hk)
    have e := DFunLike.congr_fun (he i k a b) v
    rw [comm_apply,h.high i hi k hk,map_zero,sub_zero,if_neg hka,zero_sub,
      LinearMap.neg_apply] at e
    split_ifs at e <;> simpa [h.high a ha k hk] using e
  intro p
  have hc : comm (E a b) (principalTrace E J.high p) = 0 := by
    rw [principalTrace,comm_sum]
    refine sum_eq_zero fun k hk ↦ ?_
    have hak : a ≠ k := fun e ↦ disjoint_left.mp J.disjoint ha (e.symm ▸ hk)
    have hbk : b ≠ k := fun e ↦ disjoint_left.mp J.disjoint hb (e.symm ▸ hk)
    rw [he.polynomial p a b k k,if_neg hak,if_neg hbk,sub_zero]
  have e := DFunLike.congr_fun hc v
  rw [comm_apply,h.trace,map_smul,LinearMap.zero_apply] at e
  exact (sub_eq_zero.mp e).symm

theorem Initial.matrix (h : J.Initial E t v) (he : Covariant E E)
    (i j : ↥J.axes) : J.Initial E t (J.matrix E i j v) := by
  rw [matrix_apply]
  apply (h.unit he i.property j.property).add
  split_ifs
  · exact h.smul _
  · rw [smul_zero]; exact initial_zero

theorem Initial.polynomial (h : J.Initial E t v) (he : Covariant E E)
    (p : ℝ[X]) (i j : ↥J.axes) : J.Initial E t (aeval (J.matrix E) p i j v) := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q hp hq =>
    rw [map_add,Matrix.add_apply,LinearMap.add_apply]
    exact (hp i).add (hq i)
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n generalizing i with
    | zero =>
      rw [pow_zero,mul_one,aeval_C,Algebra.algebraMap_eq_smul_one,Matrix.smul_apply,
        Matrix.one_apply,LinearMap.smul_apply]
      split_ifs
      · rw [Module.End.one_apply]; exact h.smul _
      · rw [LinearMap.zero_apply,smul_zero]; exact initial_zero
    | succ n ih =>
      rw [pow_succ',mul_left_comm (C c),map_mul,aeval_X,Matrix.mul_apply,
        LinearMap.sum_apply]
      exact initial_sum _ fun k _ ↦ (ih k).matrix he i k

end Cut

end MatrixUnit

end SpectralPolynomial

end ClassicalFPP
