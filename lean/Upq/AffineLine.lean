import Upq.SplitVariable
import Mathlib.Tactic.Module

/-! # Specialization of a triangular factor on a fixed weight space -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def Affine (r : ℕ → Weight n) : Prop :=
  ∀ p i, (r p i : ℂ) = r 0 i + (p:ℂ) * ((r 1 i:ℂ)-r 0 i)

theorem affine_upper (u : Weight n) (w : List (Fin n)) :
    Affine (fun p ↦ u - displace w p 0) := by
  intro p i
  simp only [Pi.sub_apply,displace]
  split <;> push_cast <;> ring

theorem affine_lower (v : Weight n) (w : List (Fin n)) :
    Affine (fun p ↦ v + displace w p 0) := by
  intro p i
  simp only [Pi.add_apply,displace]
  split <;> push_cast <;> ring

variable {r : ℕ → Weight n} (A) (L) (hr : Affine r)
include hr

theorem affine_down (z : ℝ) (p : ℕ) (x : L.Bundle) :
    A.down L (r p) z x = A.down L (r 0) z x +
      (p:ℂ) • (A.down L (r 1) z x - A.down L (r 0) z x) := by
  apply L.bundle_ext
  intro i
  rw [map_add,map_smul,map_sub,down_apply,down_apply,down_apply,hr p i]
  module

theorem affine_line (i : Fin (d+1)) (z : ℝ) (p : ℕ) (x : (L.power (d+1)).V) :
    A.line L (r p) i z x = A.line L (r 0) i z x +
      (p:ℂ) • (A.line L (r 1) i z x - A.line L (r 0) i z x) := by
  rw [line_apply,affine_down _ _ hr,map_add,map_smul,map_sub]
  rfl

end Order
end Upq.Angular
