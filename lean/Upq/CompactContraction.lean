import Upq.ColumnFactorization

/-! # The two compact actions on the coefficients of the polynomial -/

noncomputable section
open Finset ClassicalFPP.SpectralPolynomial.MatrixUnit
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}

theorem commutator_mul (A B C : Module.End ℂ V) :
    commutator A (B * C) = commutator A B * C + B * commutator A C :=
  comm_mul A B C

theorem commutator_one (A : Module.End ℂ V) : commutator A 1 = 0 := by
  change A * 1 - 1 * A = 0
  rw [mul_one,one_mul,sub_self]

variable (h : TensorPair.MatrixUnits E)
include h

theorem CB_upper (a b : Fin p) (i j : Fin n) :
    commutator (E (.inl a) (.inl b)) (CB E i j) = 0 := by
  simp only [CB,map_sum,commutator_mul,unit_bracket h,Sum.inl.injEq,
    reduceCtorEq,if_false,zero_sub,sub_zero,neg_mul,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_add_distrib,sum_neg_distrib,sum_ite_eq,mem_univ,if_true,neg_add_cancel]

theorem CB_covariant : Covariant (Axes.D E) (CB E) := by
  intro a b i j
  change commutator (Axes.D E a b) (CB E i j) = _
  simp only [Axes.D,CB,map_sum,commutator_mul,unit_bracket h,Sum.inr.injEq,
    reduceCtorEq,if_false,zero_sub,sub_zero,mul_neg,← sub_eq_add_neg,sum_sub_distrib]
  split_ifs <;> simp

theorem quad_upper (s : ℝ) (a b : Fin p) (i j : Fin n) :
    commutator (E (.inl a) (.inl b)) (quad E s i j) = 0 := by
  unfold quad
  split <;> simp [Axes.D,CB_upper h,commutator_one,unit_bracket h]

theorem quad_covariant (s : ℝ) : Covariant (Axes.D E) (quad E s) := by
  intro a b i j
  change commutator (Axes.D E a b) (quad E s i j) = _
  have hc : commutator (Axes.D E a b) (CB E i j) = _ := CB_covariant h a b i j
  have hn (z : ℂ) : commutator (Axes.D E a b)
      (if i = j then z • (1 : Module.End ℂ V) else 0) = 0 := by
    split <;> simp [commutator_one]
  rw [quad,map_sub,map_add,hn,zero_add,map_smul,hc]
  simp only [Axes.D,unit_bracket h,Sum.inr.injEq,quad,smul_sub]
  by_cases h₁ : b = i <;> by_cases h₂ : a = j
  · simp only [h₁,h₂,if_true]
    abel
  · simp [h₁,h₂]
  · simp [h₁,h₂,Ne.symm h₁]
    abel
  · simp [h₁,h₂]

end Upq
