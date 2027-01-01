import Upq.GridCommutator
import Upq.GridDerivative

/-! # The infinitesimal action of the source in polynomial coordinates -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable (i c d : Index p q) (j : Index r s) (u : Poly p q r s) (t : ℤ)

def rowAction (t : ℤ) (c d : Index p q) (u : Poly p q r s) :=
  transpose (columnAction t c d (transpose u))

theorem row_creator :
    rowAction t c d (creator i j u) = creator i j (rowAction t c d u) +
      if d = i then creator c j u else 0 := by
  rw [rowAction,← transpose_creator,column_creator,map_add,transpose_creator,rowAction]
  split <;> simp [transpose_creator,transpose_twice]

theorem row_annihilator :
    rowAction t c d (annihilator i j u) = annihilator i j (rowAction t c d u) -
      if c = i then (sign c * sign d) • annihilator d j u else 0 := by
  rw [rowAction,← transpose_annihilator,column_annihilator,map_sub,transpose_annihilator,rowAction]
  split <;> simp [transpose_annihilator,transpose_twice]

variable {M : LieMatrix p q} {R : Module.End ℂ (Poly p q r s)}

def Derived (R : Module.End ℂ (Poly p q r s)) (M : LieMatrix p q) (t : ℤ) : Prop :=
  ∀ u, R u = ∑ c, ∑ d, M c d • rowAction t c d u

theorem Derived.commutators (h : Derived R M t) (hr : RealTangent M) : Commutators M R := by
  constructor <;> intro i j f
  · simp only [h _,row_creator,smul_add,sum_add_distrib,map_sum,map_smul]
    simp [smul_ite]
  · simp only [h _,row_annihilator,smul_sub,sum_sub_distrib,map_sum,map_smul]
    rw [sub_eq_add_neg]
    congr 1
    rw [sum_eq_single i]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [if_pos rfl,smul_smul,hr,neg_mul,neg_smul,mul_comm,mul_comm (sign k)]
    · exact fun k _ hk ↦ by simp [hk]
    · simp

end Upq.Oscillator.Grid
end
