import Upq.OppositionWord
import Upq.AuxiliarySpace

/-! # The two triangles and the compact quadratic polynomial in (32) -/

noncomputable section
namespace Upq.Angular.Order
open LinearMap
variable {n : ℕ} (A : Order n) (L : Space n)

def earlier (j i : Fin n) : Prop := A.σ.symm j < A.σ.symm i
instance (j i) : Decidable (A.earlier j i) := inferInstanceAs (Decidable (A.σ.symm j < A.σ.symm i))

def below : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((A.row i).u : ℂ) • L.component i +
    ∑ j : Fin n, if A.earlier j i then L.E j i ∘ₗ L.component j else 0

def above : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((A.row i).v : ℂ) • L.component i +
    ∑ j : Fin n, if A.earlier i j then L.E j i ∘ₗ L.component j else 0

def U (z : ℝ) := (z : ℂ) • (1 : Module.End ℂ L.Bundle) - A.below L
def T (z : ℝ) := (z : ℂ) • (1 : Module.End ℂ L.Bundle) - A.above L
def P (z : ℝ) := A.U L z * A.T L z

def omegaF : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ∑ j : Fin n, L.E j i ∘ₗ L.component j

theorem below_apply (x : L.Bundle) (i : Fin n) :
    L.component i (A.below L x) = ((A.row i).u : ℂ) • L.component i x +
      ∑ j, if A.earlier j i then L.E j i (L.component j x) else 0 := by
  rw [below,Space.assemble_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> rfl

theorem above_apply (x : L.Bundle) (i : Fin n) :
    L.component i (A.above L x) = ((A.row i).v : ℂ) • L.component i x +
      ∑ j, if A.earlier i j then L.E j i (L.component j x) else 0 := by
  rw [above,Space.assemble_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> rfl

end Upq.Angular.Order
