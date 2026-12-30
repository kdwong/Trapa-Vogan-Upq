import Upq.DetMatrix
import Upq.DualTensor

/-! # Triangular factors of the polynomial on the compact dual -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Space

theorem contragredient_weight (L : Space n) (γ : Weight n) (x : L.Bundle) :
    x ∈ L.contragredient.weight γ ↔ ∀ k, L.component k x ∈ L.weight (γ+box k) := by
  constructor
  · intro h k i
    have he := congrArg (L.component k) (h i)
    rw [contragredient_apply,map_smul] at he
    rw [Pi.add_apply,box,Int.cast_add,add_smul]
    by_cases hi : i = k
    · subst i
      simpa using sub_eq_iff_eq_add.mp he
    · simpa [hi] using he
  · intro h i
    apply bundle_ext
    intro k
    rw [contragredient_apply,map_smul,h k,Pi.add_apply,box,Int.cast_add,add_smul]
    split
    · subst i
      simp
    · simp

end Space
namespace Order
variable (A L)

def coDown (v : Weight n) (z : ℝ) : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((z:ℂ)+v i) • L.component i +
    ∑ j, if A.earlier j i then L.E i j ∘ₗ L.component j else 0

def coUp (u : Weight n) (z : ℝ) : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((z:ℂ)+u i) • L.component i +
    ∑ j, if A.earlier i j then L.E i j ∘ₗ L.component j else 0

def coOriented (u v : Weight n) (z : ℝ) := A.coDown L v z * A.coUp L u z
def Q (z : ℝ) := A.coOriented L A.upperEnd A.lowerEnd z

theorem coDown_apply (v : Weight n) (z : ℝ) (x : L.Bundle) (i) :
    L.component i (A.coDown L v z x) = ((z:ℂ)+v i) • L.component i x +
      ∑ j, if A.earlier j i then L.E i j (L.component j x) else 0 := by
  rw [coDown,assemble_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> rfl

theorem coUp_apply (u : Weight n) (z : ℝ) (x : L.Bundle) (i) :
    L.component i (A.coUp L u z x) = ((z:ℂ)+u i) • L.component i x +
      ∑ j, if A.earlier i j then L.E i j (L.component j x) else 0 := by
  rw [coUp,assemble_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> rfl

end Order
end Upq.Angular
