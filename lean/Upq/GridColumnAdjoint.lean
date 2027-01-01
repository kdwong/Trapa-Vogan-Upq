import Upq.GridNormal
import Upq.CartanRows

/-! # The target adjoint equations for the signed column action -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable {H : Sesqui (Poly p q r s)} {g : RealGroup p q}

theorem Covariant.adjoint_columns (h : Covariant g H) (c d : Index r s) (u v : Poly p q r s) :
    H (columns c d u) v = sign c * sign d * H u (columns d c v) := by
  have hc : ∀ e : Index p q, conj (sign e) = sign e := sign_real
  have hd : ∀ e : Index r s, conj (sign e) = sign e := sign_real
  simp only [columns,normal,map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,
    smul_eq_mul,map_mul,hc,hd,h.first,h.second]
  let z (k l : Index p q) := H u (creator l d (annihilator k c v))
  trans sign d * (∑ k, sign k * z k k)
  · rw [← contract_rows g,mul_sum]
    exact sum_congr rfl fun i _ ↦ by dsimp [z]; ring
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp [z]
  linear_combination -(sign d * sign i * H u (creator i d (annihilator i c v))) * sign_sq c

def columnAction (t : ℤ) (c d : Index r s) (u : Poly p q r s) :=
  columns c d u + (if c = d then (t:ℂ) else 0) • u

theorem Covariant.adjoint (h : Covariant g H) (t : ℤ) (c d : Index r s) (u v : Poly p q r s) :
    H (columnAction t c d u) v = H u ((sign c * sign d) • columnAction t d c v) := by
  by_cases e : c = d
  · subst d
    simp [columnAction,h.adjoint_columns,sign_sq]
  · simp [columnAction,h.adjoint_columns,e,Ne.symm e]

theorem columnAction_eq {c d : Index r s} (h : sign c = sign d)
    (ht : (p:ℤ)-q = a-b) (u : Poly p q r s) :
    columnAction (a+q) c d u =
      col c d u + (if c = d then (entry (Upq.vacuum r s a b) c : ℂ) else 0) • u := by
  rw [columnAction,columns_compact h]
  by_cases he : c = d
  · subst d
    rw [if_pos rfl,if_pos rfl,if_pos rfl,sub_add_eq_add_sub,add_sub_assoc,← sub_smul]
    apply congrArg (fun k : ℂ ↦ col c c u + k • u)
    cases c <;> norm_num [sign,Upq.vacuum]
    exact_mod_cast (show a+(q:ℤ)-p = b by omega)
  simp [he]

theorem action_columns {V : Type} [AddCommGroup V] [Module ℂ V]
    {e : Poly p q r s ≃ₗ[ℂ] V} {E : Compact.Action r s V}
    (he : Rows (Grid.transpose.trans e) E a b) (hu : ColumnsAct e E)
    (ht : (p:ℤ)-q = a-b) (c d : Index r s) (f : Poly p q r s) :
    E c d (e f) = e (columnAction (a+q) c d f) := by
  by_cases h : sign c = sign d
  · rw [columnAction_eq h ht]
    have h' := he c d h (transpose f)
    simpa only [LinearEquiv.trans_apply,transpose_twice,LinearEquiv.map_add,
      LinearEquiv.map_smul,← transpose_row] using h'
  have hn : c ≠ d := fun e ↦ h (congrArg sign e)
  rw [hu c d h,columnAction,columns_cross h,if_neg hn,zero_smul,add_zero]

end Upq.Oscillator.Grid
end
