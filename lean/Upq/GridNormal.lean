import Upq.GridWeyl
import Upq.GridOperators
import Upq.GridRestriction

/-! # Normal ordering of the column operators -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

def normal (i : Index p q) (c d : Index r s) (f : Poly p q r s) :=
  (sign i * sign d) • creator i c (annihilator i d f)

def columns (c d : Index r s) (f : Poly p q r s) := ∑ i, normal i c d f

theorem sign_mismatch {i : Index p q} {c : Index r s} (h : sign i ≠ sign c) :
    sign i * sign c = -1 := by cases i <;> cases c <;> simp_all [sign]

theorem normal_compact (i : Index p q) {c d : Index r s} (h : sign c = sign d)
    (f : Poly p q r s) :
    normal i c d f = (if sign i = sign c then move (i,c) (i,d) f else -move (i,d) (i,c) f)
      - (if sign i ≠ sign c ∧ c = d then f else 0) := by
  by_cases hi : sign i = sign c
  · simp [normal,creator,annihilator,move,hi,h,sign_sq]
  have hd : sign i ≠ sign d := h ▸ hi
  rw [normal,creator,annihilator,if_neg hi,if_neg hd,sign_mismatch hd]
  simp only [LinearMap.neg_apply,LinearMap.mulLeft_apply,map_neg,neg_neg,neg_smul,one_smul,
    Derivation.coeFn_coe,if_neg hi,move,pderiv_mul]
  by_cases he : c = d
  · subst d
    simp [hi,add_comm,sub_eq_add_neg]
  · simp [he,pderiv_X_of_ne (show (i,d) ≠ (i,c) by simp [Ne.symm he])]

theorem columns_compact {c d : Index r s} (h : sign c = sign d) (f : Poly p q r s) :
    columns c d f = col c d f -
      (if c = d then (if sign c = 1 then (q:ℂ) else (p:ℂ)) • f else 0) := by
  simp_rw [columns,normal_compact _ h,sum_sub_distrib]
  rw [col]
  congr 1
  by_cases he : c = d
  · cases c <;> norm_num [he.symm,Fintype.sum_sum_type,sign,Nat.cast_smul_eq_nsmul]
  · simp [he]

theorem normal_cross (i : Index p q) {c d : Index r s} (h : sign c ≠ sign d)
    (f : Poly p q r s) :
    normal i c d f = (if sign i = sign c then X (i,c) * X (i,d) * f else 0) -
      (if sign i = sign d then pderiv (i,d) (pderiv (i,c) f) else 0) := by
  by_cases hi : sign i = sign c
  · have hd : sign i ≠ sign d := hi ▸ h
    rw [normal,creator,annihilator,if_pos hi,if_neg hd,sign_mismatch hd]
    simp [hi,h,mul_assoc]
  have hd : sign i = sign d := by cases i <;> cases c <;> cases d <;> simp_all [sign]
  rw [normal,creator,annihilator,if_neg hi,if_pos hd,hd,sign_sq]
  simp [Ne.symm h,commute f (i,d) (i,c)]

theorem columns_cross {c d : Index r s} (h : sign c ≠ sign d) (f : Poly p q r s) :
    columns c d f = cross p q c d f := by
  simp_rw [columns,normal_cross _ h,sum_sub_distrib,cross,LinearMap.sub_apply,
    create_apply,contract_apply]

end Upq.Oscillator.Grid
end
