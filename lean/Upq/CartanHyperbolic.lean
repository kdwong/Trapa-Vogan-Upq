import Upq.CartanTangent

/-! # The hyperbolic rotations of the paired coordinates -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

variable (p q) (t : Cartan (min p q))

def hyperbolic : LieMatrix p q := Matrix.of (boost p q t)

theorem direction_neg (n : ℕ) : direction p q (-t) n = -direction p q t n := by
  unfold direction
  split <;> simp

private theorem same_block {m n : ℕ} (h : min p q ≤ n) (i j : Fin m) :
    (∑ k : Fin m, (if i = k then (Real.cosh (direction p q (-t) i.val):ℂ) else 0) *
      (if k = j then (Real.cosh (direction p q t k.val):ℂ) else 0)) +
    (∑ k : Fin n, (if i.val = k.val then (Real.sinh (direction p q (-t) i.val):ℂ) else 0) *
      (if k.val = j.val then (Real.sinh (direction p q t k.val):ℂ) else 0)) =
      (if i = j then 1 else 0) := by
  simp only [direction_neg,Real.cosh_neg,Real.sinh_neg,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,if_true]
  by_cases hi : i.val < n
  · let l : Fin n := ⟨i.val,hi⟩
    have he (k : Fin n) : i.val = k.val ↔ l = k := by rw [Fin.ext_iff]
    simp only [he,sum_ite_eq,mem_univ,if_true,show l.val = i.val from rfl,← Fin.ext_iff]
    by_cases e : i = j
    · rw [if_pos e,if_pos e,if_pos e,Complex.ofReal_neg,neg_mul,← sub_eq_add_neg]
      exact_mod_cast (by simpa [sq] using Real.cosh_sq_sub_sinh_sq (direction p q t i.val))
    simp [e]
  have hi' : direction p q t i.val = 0 := by rw [direction,dif_neg (by omega)]
  simp [hi']

private theorem mixed_block {m n : ℕ} (i : Fin m) (j : Fin n) :
    (∑ k : Fin m, (if i = k then (Real.cosh (direction p q (-t) i.val):ℂ) else 0) *
      (if k.val = j.val then (Real.sinh (direction p q t k.val):ℂ) else 0)) +
    (∑ k : Fin n, (if i.val = k.val then (Real.sinh (direction p q (-t) i.val):ℂ) else 0) *
      (if k = j then (Real.cosh (direction p q t k.val):ℂ) else 0)) = 0 := by
  conv_lhs => lhs; enter [2,k]; rw [ite_mul,zero_mul]
  simp only [sum_ite_eq,mem_univ,if_true,mul_ite,mul_zero,sum_ite_eq',direction_neg,
    Real.cosh_neg,Real.sinh_neg,Complex.ofReal_neg]
  by_cases e : i.val = j.val
  · simp [e]; ring
  simp [e]

theorem hyperbolic_mul : hyperbolic p q (-t) * hyperbolic p q t = 1 := by
  ext (i|i) (j|j) <;>
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,hyperbolic,Matrix.of_apply,boost,Matrix.one_apply,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,if_false]
  · exact same_block p q t (min_le_right p q) i j
  · exact mixed_block p q t i j
  · rw [add_comm]; exact mixed_block p q t i j
  · rw [add_comm]; exact same_block p q t (min_le_left p q) i j

end Upq.Cartan
end
