import Upq.GridEquations
import Upq.CartanPull

/-! # The two linear equations for the graph of the oscillator kernel -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable (H : Sesqui (Poly p q r s)) (j : Index r s) (u v : Poly p q r s)

def xa (i : Index p q) := raised H j (exchange (.inr i)) u v
def xb (i : Index p q) := raised H j (exchange (.inl i)) u v
def da (i : Index p q) := lowered H j (exchange (.inr i)) u v
def db (i : Index p q) := lowered H j (exchange (.inl i)) u v

theorem exchange_twice (i : Both p q) : exchange (exchange i) = i := by
  rcases i with ((i|i)|(i|i)) <;> rfl

variable (a b : ℤ) (g : RealGroup p q)

theorem equation_a :
    xa (form a b g) j u v = pull ((twist j).comp (starRingEnd ℂ)) (graph g)
      (db (form a b g) j u v) := by
  funext i
  rw [xa,gaussian_equation,← Equiv.sum_comp exchange, Fintype.sum_sum_type]
  simp only [kernel,Matrix.submatrix_apply,exchange_twice,joint,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,map_zero,zero_smul,sum_const_zero,add_zero,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply]
  rfl

theorem equation_b :
    da (form a b g) j u v = pull (twist j) (graph g) (xb (form a b g) j u v) := by
  apply (graph_other_iff _ _ _ _).mp
  funext i
  rw [xb,gaussian_equation,← Equiv.sum_comp exchange, Fintype.sum_sum_type]
  simp only [kernel,Matrix.submatrix_apply,exchange_twice,joint,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.zero_apply,map_zero,zero_smul,sum_const_zero,zero_add,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Matrix.transpose_apply]
  rfl

end Upq.Oscillator.Grid
end
