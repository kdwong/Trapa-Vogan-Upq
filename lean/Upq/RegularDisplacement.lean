import Upq.LinearDisplacement
import Upq.PlaneInverse

/-! # Intertwining for signed regular parameters -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L : Space n} {u v : Weight n} {x : L.Bundle}

theorem up_swap_regular (A : Order n) (hg : u + v = A.γ)
    (σ : Perm (Fin n)) (i j : Fin n)
    (hi : i.val+1 = j.val) (ha : A.γ (σ j) ≤ A.γ (σ i))
    (hs : 0 < orientationRadius u v (σ i)-orientationRadius u v (σ j) +
      Space.diff A.γ (σ i) (σ j)/2+1) 
    (hl : L.Rational) (hx : x ∈ L.defining.weight A.γ) (z : ℝ) :
    L.defining.exchange A.γ (σ i) (σ j)
      (orientationRadius u v (σ i)-orientationRadius u v (σ j))
      ((A.reorder σ).up L v z x) =
    (A.reorder (σ * swap i j)).up L v z
      (L.defining.exchange A.γ (σ i) (σ j)
      (orientationRadius u v (σ i)-orientationRadius u v (σ j)) x) := by

  rcases le_or_gt (orientationRadius u v (σ j)) (orientationRadius u v (σ i)) with ht|ht
  · exact A.up_swap hg σ i j hi ht hl hx z
  let t := orientationRadius u v (σ i) - orientationRadius u v (σ j)
  have hne : σ i ≠ σ j := σ.injective.ne (by omega)
  have he := hl.defining.exchange_reverse hne ha (sub_neg.mpr ht) hs hx
  have hp := hl.defining.exchange_stable (σ i) (σ j) t hx
  have hr := A.up_swap hg (σ * swap i j) i j hi
    (by simp only [Perm.mul_apply,swap_apply_left,swap_apply_right]; exact ht.le) hl hp z
  rw [mul_assoc,swap_mul_self,mul_one,Perm.mul_apply,Perm.mul_apply,swap_apply_left,
    swap_apply_right,← neg_sub,he.2] at hr
  rw [← hr]
  exact (hl.defining.exchange_reverse hne ha (sub_neg.mpr ht) hs
    ((A.reorder (σ * swap i j)).up_weight v z hl hp)).1

end Upq.Angular.Order
