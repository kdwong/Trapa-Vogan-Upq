import Upq.CasimirHighest

/-! # Adding one box to a highest weight -/

noncomputable section
open Finset
namespace Upq.Angular
variable {n : ℕ}

theorem casimir_diagonal (δ : Weight n) (k : Fin n) :
    (∑ i, ((δ + box k) i : ℂ) * (δ + box k) i) =
      (∑ i, (δ i : ℂ) * δ i) + (2 * δ k + 1) := by
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single k]
  · simp [box]
    ring
  · intro i _ hi
    simp [box,hi]
  · simp

theorem casimir_difference (δ : Weight n) (k i j : Fin n) :
    (if i < j then ((δ+box k) i : ℂ) - (δ+box k) j else 0) -
      (if i < j then (δ i : ℂ) - δ j else 0) =
    (if k = i then (if k < j then (1 : ℂ) else 0) else 0) -
      (if k = j then (if i < k then (1 : ℂ) else 0) else 0) := by
  by_cases hi : k = i <;> by_cases hj : k = j <;> subst_vars <;>
    simp only [Pi.add_apply,Int.cast_add,box] <;>
    split_ifs <;> first | omega | (push_cast; ring)

theorem casimir_increment (δ : Weight n) (k : Fin n) :
    casimirValue (δ+box k) - casimirValue δ = n + 2 * ((δ k : ℂ) - k.val) := by
  have ha : (∑ j, if k < j then (1 : ℂ) else 0) = (n : ℂ)-1-k.val := by
    rw [← sum_filter,show univ.filter (fun j ↦ k < j) = Ioi k by ext; simp,sum_const,
      Fin.card_Ioi]
    have hn := k.isLt
    rw [nsmul_eq_mul,mul_one,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  have hb : (∑ i, if i < k then (1 : ℂ) else 0) = k.val := by
    rw [← sum_filter,show univ.filter (fun i ↦ i < k) = Iio k by ext; simp,sum_const,
      Fin.card_Iio,nsmul_eq_mul,mul_one]
  rw [casimirValue,casimirValue,casimir_diagonal,add_sub_add_comm,add_sub_cancel_left]
  simp only [← sum_sub_distrib,casimir_difference]
  simp only [sum_sub_distrib,sum_ite_eq,sum_ite_irrel,mem_univ,if_true,sum_const_zero,ha,hb]
  ring

end Upq.Angular
