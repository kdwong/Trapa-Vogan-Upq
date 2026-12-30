import Upq.TriangleAdjoints

/-! # The quadratic polynomial for either orientation of each pair -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order

def oriented (A : Order n) (L : Space n) (u v : Weight n) (z : ℝ) : Module.End ℂ L.Bundle :=
  A.down L u z * A.up L v z

theorem oriented_P (A : Order n) (L : Space n) (z : ℝ) :
    A.oriented L A.upperEnd A.lowerEnd z = A.P L z := by rw [oriented,down_eq,up_eq,P]

theorem oriented_weight (A : Order n) (u v : Weight n) (z : ℝ) (hl : L.Rational)
    {γ : Weight n} {x : L.Bundle} (hx : x ∈ L.defining.weight γ) :
    A.oriented L u v z x ∈ L.defining.weight γ :=
  A.down_weight u z hl (A.up_weight v z hl hx)

def displaced (A : Order n) (u v : Weight n) (r : ℤ) : Order n :=
  ⟨fun i ↦ pair (u i+r) (v i-r),A.σ⟩

def Wide (u v : Weight n) (r : ℤ) : Prop := ∀ i, v i-r ≤ u i+r

theorem eventually_wide (u v : Weight n) : ∃ r : ℤ, Wide u v r ∧ Wide u v (r+1) := by
  let r := ∑ j, |v j-u j|
  have h (i : Fin n) : |v i-u i| ≤ r := single_le_sum (f := fun j ↦ |v j-u j|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ i)
  exact ⟨r,fun i ↦ by have := (le_abs_self _).trans (h i); have := (abs_nonneg _).trans (h i); omega,fun i ↦ by have := (le_abs_self _).trans (h i); have := (abs_nonneg _).trans (h i); omega⟩

variable (A) {u v : Weight n} {r : ℤ}

theorem displaced_γ (hr : Wide u v r) : (A.displaced u v r).γ = u + v := by
  funext i
  simp only [γ,displaced,Row.γ,pair,max_eq_left (hr i),min_eq_right (hr i),Pi.add_apply]
  omega

def orientationRadius (u v : Weight n) (i : Fin n) : ℝ := (↑(u i-v i : ℤ) : ℝ)/2

theorem displaced_radius (hr : Wide u v r) (i : Fin n) :
    (A.displaced u v r).ν i = orientationRadius u v i + r := by
  simp only [ν,Row.radius,Row.diameter,displaced,pair,max_eq_left (hr i),min_eq_right (hr i),
    orientationRadius]
  push_cast
  ring

theorem displaced_U (hr : Wide u v r) (L : Space n) (z : ℝ) (x : L.Bundle) :
    (A.displaced u v r).U L z x = A.down L u z x - (r:ℂ) • x := by
  apply L.bundle_ext
  intro i
  rw [← down_eq,down_apply,map_sub,down_apply,map_smul]
  simp only [upperEnd,displaced,pair,max_eq_left (hr i),Int.cast_add,earlier]
  rw [sub_add_eq_sub_sub,sub_smul,sub_right_comm]
  rfl

theorem displaced_T (hr : Wide u v r) (L : Space n) (z : ℝ) (x : L.Bundle) :
    (A.displaced u v r).T L z x = A.up L v z x + (r:ℂ) • x := by
  apply L.bundle_ext
  intro i
  rw [← up_eq,up_apply,map_add,up_apply,map_smul]
  simp only [lowerEnd,displaced,pair,min_eq_right (hr i),Int.cast_sub,earlier]
  rw [sub_sub_eq_add_sub,add_sub_right_comm (z:ℂ) (r:ℂ) (v i:ℂ),add_smul,add_sub_right_comm]
  rfl

theorem displaced_P (hr : Wide u v r) (L : Space n) (z : ℝ) (x : L.Bundle) :
    (A.displaced u v r).P L z x =
      A.oriented L u v z x + (r:ℂ) • (A.down L u z x - A.up L v z x) - (r:ℂ)^2 • x := by
  rw [P,Module.End.mul_apply,A.displaced_T hr,A.displaced_U hr,map_add,map_smul,
    oriented,Module.End.mul_apply]
  module

end Order
end Upq.Angular
