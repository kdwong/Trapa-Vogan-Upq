import Upq.Aq.RootConstant

/-! # The dual compact character in the lower variables -/

noncomputable section
open Finset Equiv Filter
open scoped Classical
namespace Upq.Aq.Pf.Refine
variable {p q : ℕ} {α : Type} [Fintype α] [DecidableEq α]
  (C : α → ℤ) (B : Fin q → ℤ)

open CompactWeights

def lowerCharacter (α : Type) (q : ℕ) (E : Multiset ℤ) : Formal α q :=
  ∑ b ∈ box q E, AddMonoidAlgebra.single (0,-b)
    ((Module.finrank ℂ ((typeOf q E).weight b)) : ℂ)

def lowerFactors (α : Type) (q : ℕ) : Formal α q :=
  ∏ i, ∏ j > i, (1 - monomial (0,basic i - basic j))

variable (Y : Torus q) (n : ℕ)
omit [DecidableEq α]

private theorem lower_single (F : Formal α q) (b : Fin q → ℤ) (c : ℂ) :
    finiteUpper C B Y n (F * AddMonoidAlgebra.single (0,b) c) =
      finiteUpper C B Y n F * (c * torusPower Y b) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]
  | single w k =>
    simp only [AddMonoidAlgebra.single_mul_single,finiteUpper,AddMonoidAlgebra.liftNC_single,
      AddMonoidHom.id_apply]
    change k*c * ((∏ i, finiteRow (C i) B n ((w.1 + 0) i) Y) * torusPower Y (w.2 + b)) =
      k * ((∏ i, finiteRow (C i) B n (w.1 i) Y) * torusPower Y w.2) * (c * torusPower Y b)
    rw [add_zero,power_add]
    ring

theorem lowerCharacter_apply (E : Multiset ℤ) (F : Formal α q) :
    finiteUpper C B Y n (F * lowerCharacter α q E) =
      finiteUpper C B Y n F * Contours.dualCharacter E Y := by
  simp only [lowerCharacter,Contours.dualCharacter,mul_sum,map_sum,lower_single,power_neg,div_eq_mul_inv]

private theorem lower_prod {ι : Type} (s : Finset ι) (f : ι → Formal α q) (g : ι → ℂ)
    (h : ∀ i (F : Formal α q), finiteUpper C B Y n (F * f i) =
      finiteUpper C B Y n F * g i) (F : Formal α q) :
    finiteUpper C B Y n (F * ∏ i ∈ s, f i) = finiteUpper C B Y n F * ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,prod_insert hi,← mul_assoc,ih,h,mul_assoc]

private theorem power_basic (j : Fin q) : torusPower Y (basic j) = Y.y j := by
  simp [torusPower,basic]

theorem lowerFactors_apply (F : Formal α q) :
    finiteUpper C B Y n (F * lowerFactors α q) =
      finiteUpper C B Y n F * lowerDual Y := by
  unfold lowerFactors lowerDual
  apply lower_prod
  intro i
  apply lower_prod
  intro j F
  rw [mul_sub,mul_one,map_sub,monomial,lower_single,one_mul,sub_eq_add_neg (basic i),
    power_add,power_neg,power_basic,power_basic,mul_sub,mul_one,div_eq_mul_inv]

end Upq.Aq.Pf.Refine
end
