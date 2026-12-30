import Upq.TriangleWeights
import Upq.LowerTriangle

/-! # Triangular factors with prescribed signed endpoints -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable (A) (L) (u v : Fin n → ℤ) (z : ℝ)

def down : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((z : ℂ) - u i) • L.component i -
    ∑ j, if A.earlier j i then L.E j i ∘ₗ L.component j else 0

def up : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((z : ℂ) - u i) • L.component i -
    ∑ j, if A.earlier i j then L.E j i ∘ₗ L.component j else 0

theorem down_apply (x : L.Bundle) (i : Fin n) :
    L.component i (A.down L u z x) = ((z:ℂ) - u i) • L.component i x -
      ∑ j, if A.earlier j i then L.E j i (L.component j x) else 0 := by
  rw [down,Space.assemble_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> rfl

theorem up_apply (x : L.Bundle) (i : Fin n) :
    L.component i (A.up L u z x) = ((z:ℂ) - u i) • L.component i x -
      ∑ j, if A.earlier i j then L.E j i (L.component j x) else 0 := by
  rw [up,Space.assemble_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> rfl

theorem down_eq : A.down L A.upperEnd z = A.U L z := by
  apply LinearMap.ext
  intro x
  apply L.bundle_ext
  intro i
  rw [down_apply,U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,
    map_smul,below_apply,sub_smul,sub_add_eq_sub_sub]
  rfl

theorem up_eq : A.up L A.lowerEnd z = A.T L z := by
  apply LinearMap.ext
  intro x
  apply L.bundle_ext
  intro i
  rw [up_apply,T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,
    map_smul,above_apply,sub_smul,sub_add_eq_sub_sub]
  rfl

end Order
end Upq.Angular
