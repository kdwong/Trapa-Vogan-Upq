import Upq.SignedInduction

/-! # Reversing the endpoints in the final position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {u v : Weight n} {σ : Perm (Fin n)} {D : Rows}


theorem oriented_last (A : Order n) (L : Space n) (u v : Weight n) {i : Fin n}
    (hi : FinalLabel A.σ i) (z : ℝ) :
    A.oriented L (Function.update u i (v i)) (Function.update v i (u i)) z =
    A.oriented L u v z := by
  have hn (k) : ¬ A.earlier i k := not_lt.mpr (hi k)
  have he (a : Weight n) (x : L.Bundle) :
      L.component i (A.up L a z x) = ((z:ℂ)-a i) • L.component i x := by
    rw [up_apply]
    simp only [if_neg (hn _),sum_const_zero,sub_zero]
  have hg (j) (hj : j ≠ i) (x : L.Bundle) :
      L.component j (A.up L (Function.update v i (u i)) z x) = L.component j (A.up L v z x) := by
    rw [up_apply,up_apply,Function.update_of_ne hj]
  apply LinearMap.ext
  intro x
  apply L.bundle_ext
  intro k
  rw [oriented,oriented,Module.End.mul_apply,Module.End.mul_apply,down_apply,down_apply]
  congr 1
  · by_cases hk : k = i
    · subst k
      rw [Function.update_self,he,he,Function.update_self,smul_comm]
    · rw [Function.update_of_ne hk,hg k hk]
  · refine sum_congr rfl (fun j _ ↦ ?_)
    by_cases h : j = i
    · subst j
      rw [if_neg (hn k),if_neg (hn k)]
    · rw [hg j h]

end Upq.Angular.Order
