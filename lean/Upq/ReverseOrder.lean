import Upq.Position
import Upq.TriangleAdjoints

/-! # The two triangular factors in opposite orders -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Order
variable (A) (L) (u) (z : ℝ)

def reverse : Order n := ⟨A.row,A.σ * Fin.revPerm⟩

@[simp] theorem reverse_reverse : A.reverse.reverse = A := by
  have h : (Fin.revPerm : Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i
    simp
  simp [reverse,mul_assoc,h]

@[simp] theorem reverse_earlier (i j : Fin n) :
    A.reverse.earlier i j ↔ A.earlier j i := by
  simp [reverse,earlier,Perm.mul_def]

@[simp] theorem reverse_γ : A.reverse.γ = A.γ := rfl

theorem reverse_down : A.reverse.down L u z = A.up L u z := by
  apply LinearMap.ext
  intro x
  apply L.bundle_ext
  intro i
  simp only [down_apply,up_apply,reverse_earlier]

theorem reverse_up : A.reverse.up L u z = A.down L u z := by
  rw [← reverse_down,reverse_reverse]

theorem down_linear (w : ℝ) (x : L.Bundle) :
    A.down L u (z+w) x = A.down L u z x + (w:ℂ) • x := by
  apply L.bundle_ext
  intro i
  rw [down_apply,map_add,down_apply,map_smul,Complex.ofReal_add]
  module

theorem tensor_down (f : L.V →ₗ[ℂ] N.V) (hf : ∀ i j v, N.E i j (f v) = f (L.E i j v))
    (x : L.Bundle) :
    A.down N u z (L.tensorMap N f x) = L.tensorMap N f (A.down L u z x) := by
  apply N.bundle_ext
  intro i
  simp only [down_apply,tensor_component,hf,map_sub,map_smul,map_sum,apply_ite f,map_zero]

end Order
end Upq.Angular
