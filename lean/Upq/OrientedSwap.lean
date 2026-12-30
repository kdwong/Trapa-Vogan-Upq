import Upq.OrientedPolynomial
import Upq.PlanePolynomial

/-! # Adjacent exchanges with signed inducing parameters -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order

theorem oriented_of_displaced {A B : Order n} {u v : Weight n} {z : ℝ}
    {X : Module.End ℂ L.Bundle} {x : L.Bundle}
    (he : ∀ r, Wide u v r →
      X ((A.displaced u v r).P L z x) = (B.displaced u v r).P L z (X x)) :
    X (A.oriented L u v z x) = B.oriented L u v z (X x) := by
  obtain ⟨r,hr,hs⟩ := eventually_wide u v
  have h (t) (ht : Wide u v t) :=
    he t ht
  have e := h r hr
  have e' := h (r+1) hs
  rw [A.displaced_P hr,B.displaced_P hr,map_sub,map_add,map_smul,map_smul] at e
  rw [A.displaced_P hs,B.displaced_P hs,map_sub,map_add,map_smul,map_smul] at e'
  push_cast at e'
  have heq := congrArg₂ (fun a b : L.Bundle ↦ ((r:ℂ)+1) • a - (r:ℂ) • b) e e'
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr heq]
  module

theorem oriented_swap (A : Order n) {u v : Weight n} (hg : u + v = A.γ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i.val+1 = j.val) (ht : orientationRadius u v (σ j) ≤ orientationRadius u v (σ i))
    (hl : L.Rational) {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (z : ℝ) :
    L.defining.exchange A.γ (σ i) (σ j)
      (orientationRadius u v (σ i)-orientationRadius u v (σ j))
      ((A.reorder σ).oriented L u v z x) =
    (A.reorder (σ * Equiv.swap i j)).oriented L u v z
      (L.defining.exchange A.γ (σ i) (σ j)
      (orientationRadius u v (σ i)-orientationRadius u v (σ j)) x) := by
  apply oriented_of_displaced
  intro r hr
  have hγ := (A.displaced_γ hr).trans hg
  have hh := (A.displaced u v r).polynomial_swap σ i j hi
    (by rw [A.displaced_radius hr,A.displaced_radius hr]; exact add_le_add_left ht _)
    hl (show x ∈ L.defining.weight _ by rw [hγ]; exact hx) z
  rw [hγ,A.displaced_radius hr,A.displaced_radius hr,add_sub_add_right_eq_sub] at hh
  exact hh

end Order
end Upq.Angular
