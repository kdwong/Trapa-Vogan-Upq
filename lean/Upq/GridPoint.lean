import Upq.GridSites

/-! # Evaluation at the identity matrix in each of the four squares -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

variable (hr : p+q ≤ r) (hs : p+q ≤ s)

def point (u : Slot p q r s) : ℂ :=
  if u.2 = positiveSite hr hs u.1 ∨ u.2 = negativeSite hr hs u.1 then 1 else 0

theorem eval_pos (u i : Index p q) :
    point hr hs (u,positiveSite hr hs i) = if i = u then 1 else 0 := by
  simp [point,(positiveSite_injective hr hs).eq_iff,separate hr hs]

theorem eval_neg (u i : Index p q) :
    point hr hs (u,negativeSite hr hs i) = if i = u then 1 else 0 := by
  simp [point,(negativeSite_injective hr hs).eq_iff,Ne.symm (separate hr hs _ _)]

theorem first_pos (i j : Index p q) (f : Poly p q r s) :
    eval (point hr hs) (first r s True i j f) =
      eval (point hr hs) (pderiv (j,positiveSite hr hs i) f) := by
  rw [first,fields_sum,map_sum,sum_eq_single (positiveSite hr hs i)]
  · simp [sign_pos,Derivation.smul_apply,eval_pos]
  · intro k _ hk
    by_cases hn : k = negativeSite hr hs i
    · subst k
      simp [sign_neg,sign_distinct]
    · split <;> simp [Derivation.smul_apply,point,hk,hn]
  · simp

theorem first_neg (i j : Index p q) (f : Poly p q r s) :
    eval (point hr hs) (first r s False i j f) =
      eval (point hr hs) (pderiv (j,negativeSite hr hs i) f) := by
  rw [first,fields_sum,map_sum,sum_eq_single (negativeSite hr hs i)]
  · simp [sign_neg,sign_distinct,Derivation.smul_apply,eval_neg]
  · intro k _ hk
    by_cases hn : k = positiveSite hr hs i
    · subst k
      simp [sign_pos]
    · split <;> simp [Derivation.smul_apply,point,hk,hn]
  · simp

theorem col_pos (i j : Index p q) (h : sign i = sign j) (f : Poly p q r s) :
    eval (point hr hs) (col (positiveSite hr hs i) (positiveSite hr hs j) f) =
      eval (point hr hs) (pderiv (i,positiveSite hr hs j) f) := by
  rw [col,map_sum,sum_eq_single i]
  · simp [sign_pos,move,eval_pos]
  · intro k _ hk
    by_cases he : j = k
    · subst k
      simp [sign_pos,h,move,eval_pos,Ne.symm hk]
    · split <;> simp [move,eval_pos,Ne.symm hk,he]
  · simp

theorem col_neg (i j : Index p q) (h : sign i = sign j) (f : Poly p q r s) :
    eval (point hr hs) (col (negativeSite hr hs i) (negativeSite hr hs j) f) =
      -eval (point hr hs) (pderiv (j,negativeSite hr hs i) f) := by
  rw [col,map_sum,sum_eq_single j]
  · simp [sign_neg,h,sign_distinct,move,eval_neg]
  · intro k _ hk
    by_cases he : i = k
    · subst k
      simp [sign_neg,sign_distinct,move,eval_neg,Ne.symm hk]
    · split <;> simp [move,eval_neg,Ne.symm hk,he]
  · simp

end Upq.Oscillator.Grid
end
