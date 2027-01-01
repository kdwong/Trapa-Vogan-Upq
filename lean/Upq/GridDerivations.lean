import Upq.GridSupport
import Upq.CompactDiagonal
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # The two independent compact actions on the signed polynomials -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

abbrev FieldOp (σ : Type) := Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)

theorem fields_sum {σ ι : Type} (S : Finset ι) (D : ι → FieldOp σ)
    (f : MvPolynomial σ ℂ) : (∑ i ∈ S, D i) f = ∑ i ∈ S, D i f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi,sum_insert hi,Derivation.add_apply,ih]

/-- The defining row actions on the two sets of variables.
The second set will carry the negative transpose action. -/
def first (r s : ℕ) (t : Prop) (i j : Index p q) : FieldOp (Slot p q r s) :=
  ∑ k : Index r s, if (sign i = sign k ↔ t) then
    (X (i,k) : Poly p q r s) • pderiv (j,k) else 0

def second (p q : ℕ) (t : Prop) (k l : Index r s) : FieldOp (Slot p q r s) :=
  ∑ i : Index p q, if (sign i = sign k ↔ t) then
    (X (i,k) : Poly p q r s) • pderiv (i,l) else 0

theorem first_X (t : Prop) (i j u : Index p q) (v : Index r s) :
    first r s t i j (X (u,v)) = if u = j ∧ (sign i = sign v ↔ t) then X (i,v) else 0 := by
  rw [first,fields_sum,sum_eq_single v]
  · split <;> rename_i he <;> by_cases h : u = j <;> simp [Derivation.smul_apply,pderiv_X,h,he]
  · intro l _ hl
    split <;> simp [Derivation.smul_apply,pderiv_X,Ne.symm hl]
  · simp

theorem second_X (t : Prop) (k l : Index r s) (u : Index p q) (v : Index r s) :
    second p q t k l (X (u,v)) = if v = l ∧ (sign u = sign k ↔ t) then X (u,k) else 0 := by
  rw [second,fields_sum,sum_eq_single u]
  · split <;> rename_i he <;> by_cases h : v = l <;> simp [Derivation.smul_apply,pderiv_X,h,he]
  · intro i _ hi
    split <;> simp [Derivation.smul_apply,pderiv_X,Ne.symm hi]
  · simp

theorem row_decomposition (i j : Index p q) (h : sign i = sign j) (f : Poly p q r s) :
    row i j f = first r s True i j f - first r s False j i f := by
  rw [row,first,first,fields_sum,fields_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  by_cases he : sign i = sign k <;>
    simp [move,← h,he,Derivation.smul_apply]

theorem col_decomposition (k l : Index r s) (h : sign k = sign l) (f : Poly p q r s) :
    col k l f = second p q True k l f - second p q False l k f := by
  rw [col,second,second,fields_sum,fields_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases he : sign i = sign k <;>
    simp [move,← h,he,Derivation.smul_apply]

end Upq.Oscillator.Grid
end
