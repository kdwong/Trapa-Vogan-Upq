import Upq.GridRowAction

/-! # Vacuum and quadratic terms of the normalized oscillator coefficient -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable (a b : ℤ) (g : RealGroup p q) (i : Fin p) (k : Fin q)

theorem vacuum_value (hd : (r:ℤ)-s = a-b) :
    form (r := r) (s := s) a b g 1 1 = correction g a b r := by
  have he : (1 : Poly p q r s) = mon 0 := by simp [mon,monomial_zero']
  rw [he,form_mon,line,(lift_exists g).choose_spec.cancel hd]
  have hp (j : Index r s) : powers (0 : Expo p q r s) j = 0 := rfl
  simp [factor,hp,vacuum]

theorem quadratic (j : Index r s) :
    form a b g (X (.inl i,j) * X (.inr k,j)) 1 =
      twist j (conj (graph g (.inr k) (.inl i))) *
        form (r := r) (s := s) a b g 1 1 := by
  have he := congrFun (equation_a j (X (.inr k,j)) 1 a b g) (.inl i)
  rw [xa,show exchange (.inr (.inl i : Index p q)) = .inl (.inl i) from rfl,raised,
    LinearMap.comp_apply,LinearMap.mulLeft_apply] at he
  rw [he,pull,sum_eq_single (.inr k)]
  · change _ * form a b g (pderiv (.inr k,j) (X (.inr k,j))) 1 = _
    rw [pderiv_X_self]
    rfl
  · rintro (l|l) _ hl
    · change _ * form a b g (X (.inr k,j)) (pderiv (.inl l,j) 1) = _
      simp
    · change _ * form a b g (pderiv (.inr l,j) (X (.inr k,j))) 1 = _
      have hn : (Sum.inr (α := Fin p) k,j) ≠ (.inr l,j) := by simpa using Ne.symm hl
      simp [pderiv_X_of_ne hn]
  · simp

theorem row_on_one {c d : Index p q} (hc : sign c = sign d) (hd : (r:ℤ)-s = a-b) :
    rowAction (a+s) c d (1 : Poly p q r s) =
    (if c = d then (entry (Upq.vacuum p q a b) c : ℂ) else 0) • (1 : Poly p q r s) := by
  rw [rowAction,columnAction_eq hc hd]
  rw [map_add,LinearEquiv.map_smul]
  simp [transpose_apply,col,move]

theorem row_on_one_cross {c d : Index p q} (h : sign c ≠ sign d) (t : ℤ) :
    rowAction t c d (1 : Poly p q r s) =
      ∑ j : Index r s, if sign j = sign c then X (c,j) * X (d,j) else 0 := by
  have he : c ≠ d := fun e ↦ h (congrArg sign e)
  rw [rowAction,columnAction,columns_cross h,if_neg he,zero_smul,add_zero,cross,LinearMap.sub_apply,
    create_apply,contract_apply]
  simp [transpose_apply,map_sum,apply_ite (rename Prod.swap)]

end Upq.Oscillator.Grid
end
