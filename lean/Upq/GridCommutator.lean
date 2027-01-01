import Upq.GridCanonical
import Upq.GridColumnAdjoint

/-! # Commutation of the Lie algebra action with the Weyl generators -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable (i k : Index p q) (c d l : Index r s) (u : Poly p q r s) (t : ℤ)

theorem normal_creator :
    normal i c d (creator k l u) = creator k l (normal i c d u) +
      if i = k ∧ d = l then creator k c u else 0 := by
  rw [normal,canonical,map_add,smul_add,creators,normal,map_smul]
  by_cases e : i = k ∧ d = l
  · obtain ⟨rfl,rfl⟩ := e
    simp [smul_smul,mul_mul_mul_comm (sign i) (sign d) (sign i) (sign d),sign_sq]
  simp [e]

theorem normal_annihilator :
    normal i c d (annihilator k l u) = annihilator k l (normal i c d u) -
      if i = k ∧ c = l then (sign c * sign d) • annihilator k d u else 0 := by
  rw [normal,annihilators,normal,map_smul,canonical,smul_add]
  by_cases e : i = k ∧ c = l
  · obtain ⟨rfl,rfl⟩ := e
    simp [smul_smul,mul_mul_mul_comm (sign i) (sign d) (sign i) (sign c),
      sign_sq,mul_comm (sign d) (sign c)]
  simp [show ¬ (k = i ∧ l = c) by simpa [eq_comm] using e,e]

theorem column_creator :
    columnAction t c d (creator i l u) = creator i l (columnAction t c d u) +
      if d = l then creator i c u else 0 := by
  simp only [columnAction,columns,normal_creator,sum_add_distrib,map_add,map_sum,map_smul]
  simp [ite_and,add_right_comm]

theorem column_annihilator :
    columnAction t c d (annihilator i l u) = annihilator i l (columnAction t c d u) -
      if c = l then (sign c * sign d) • annihilator i d u else 0 := by
  simp only [columnAction,columns,normal_annihilator,sum_sub_distrib,map_add,map_sum,map_smul]
  simp [ite_and,sub_add_eq_add_sub]

end Upq.Oscillator.Grid
end
