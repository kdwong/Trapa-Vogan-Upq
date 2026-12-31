import Upq.Aq.LeviNumerator

/-! # Weyl numerators on a chamber wall -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α κ : Type} [Fintype α] [DecidableEq α] (c : α → κ)

theorem numerator_move (x : α → ℤ) (σ : Perm α) (h : ∀ i, c (σ i) = c i) :
    numerator c (x ∘ σ) = (σ.sign:ℤ) • numerator c x := by
  rw [numerator,numerator,Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro π
  simp only [Equiv.coe_mulLeft,Perm.mul_apply,h]
  split
  · rw [map_mul,Units.val_mul,AddMonoidAlgebra.smul_single,smul_eq_mul,← mul_assoc,
      ← Units.val_mul,Int.units_mul_self,Units.val_one,one_mul]
    rfl
  rw [smul_zero]

theorem singular_numerator (x : α → ℤ) {i j : α} (hij : i ≠ j)
    (hc : c i = c j) (hx : x i = x j) : numerator c x = 0 := by
  have he := numerator_move c x (swap i j) (apply_swap_eq_self hc)
  rw [show x ∘ swap i j = x from funext (apply_swap_eq_self hx),
    show ((swap i j).sign : ℤ) = -1 by simp [Perm.sign_swap hij],neg_one_smul] at he
  ext k
  have hm := congrArg (fun Y : RingOf α ↦ Y.coeff k) he
  simp only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply] at hm
  simp only [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  omega

end Upq.Aq.Pf.WeylTensor
end
