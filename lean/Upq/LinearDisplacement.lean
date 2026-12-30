import Upq.OrientedSwap

/-! # Separating the upper triangular factor by one integral displacement -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L : Space n} {u v : Weight n} {x : L.Bundle}

theorem subtract_one (A : Order n) (u v : Weight n) (L : Space n) (z : ℝ) (x : L.Bundle) :
    A.oriented L (fun i ↦ u i + 1) (fun i ↦ v i - 1) (z-1) x =
    A.oriented L u v z x - (2:ℂ) • A.up L v z x := by
  have he : A.up L (fun i ↦ v i-1) (z-1) x = A.up L v z x := by
    apply L.bundle_ext
    intro i
    rw [up_apply,up_apply]
    push_cast
    rw [sub_sub_sub_cancel_right]
  rw [oriented,oriented,Module.End.mul_apply,Module.End.mul_apply,he]
  apply L.bundle_ext
  intro i
  rw [down_apply,map_sub,down_apply,map_smul]
  push_cast
  module

theorem up_swap (A : Order n) (hg : u + v = A.γ)
    (σ : Perm (Fin n)) (i j : Fin n)
    (hi : i.val+1 = j.val) (ht : orientationRadius u v (σ j) ≤ orientationRadius u v (σ i))
    (hl : L.Rational) (hx : x ∈ L.defining.weight A.γ) (z : ℝ) :
    L.defining.exchange A.γ (σ i) (σ j)
      (orientationRadius u v (σ i)-orientationRadius u v (σ j))
      ((A.reorder σ).up L v z x) =
    (A.reorder (σ * swap i j)).up L v z
      (L.defining.exchange A.γ (σ i) (σ j)
      (orientationRadius u v (σ i)-orientationRadius u v (σ j)) x) := by
  let a := fun i ↦ u i+1
  let c := fun i ↦ v i-1
  have h : a+c = A.γ := by
    rw [← hg]
    funext i
    simp [a,c]
  have hr (k) : orientationRadius a c k = orientationRadius u v k + 1 := by
    unfold orientationRadius a c
    push_cast
    ring
  have he := A.oriented_swap h σ i j hi (by rw [hr,hr]; exact add_le_add_left ht _) hl hx (z-1)
  rw [hr,hr,add_sub_add_right_eq_sub,subtract_one,subtract_one,map_sub,map_smul,
    A.oriented_swap hg σ i j hi ht hl hx z,sub_right_inj] at he
  exact smul_right_injective L.Bundle (two_ne_zero' ℂ) he

end Upq.Angular.Order
