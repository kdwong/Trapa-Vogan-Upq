import Upq.AdjugateScalar
import Upq.SignedAdjugate

/-! # Separation conditions for moving a single endpoint down by one -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order

def Touches (A : Order n) (j : Fin n) (s : ℤ) :=
  s = A.upperEnd j ∨ s = A.lowerEnd j

structure Movable (A : Order n) (j : Fin n) (s : ℤ) : Prop where
  atLabel : A.Touches j s
  left : ∀ i < j, ¬ A.Touches i (s-1)
  right : ∀ i > j, ¬ A.Touches i s

variable {a : ℤ}

theorem Movable.cast (h : A.Movable j a) :
    (a:ℝ) = A.upperEnd j ∨ (a:ℝ) = A.lowerEnd j := by
  rcases h.atLabel with e|e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by rw [e])

theorem Movable.nonzero (h : A.Movable j a) : A.minor a j ≠ 0 := by
  have hc (u : Weight n) (hu : ∀ i, A.Touches i (u i)) : cleared u a j ≠ 0 := by
    apply mul_ne_zero
    · refine prod_ne_zero_iff.mpr fun k hk he ↦ h.left k (mem_Iio.mp hk) ?_
      have he' : a - u k - 1 = 0 := by exact_mod_cast he
      rw [show a - 1 = u k by omega]
      exact hu _
    · refine prod_ne_zero_iff.mpr fun k hk he ↦ h.right k (mem_Ioi.mp hk) ?_
      have he' : a = u k := by exact_mod_cast sub_eq_zero.mp he
      rw [he']
      exact hu _
  exact mul_ne_zero (hc _ fun _ ↦ Or.inl rfl) (hc _ fun _ ↦ Or.inr rfl)

end Order
end Upq.Angular
