import Upq.GridCompact

/-! # The polynomial degree operator -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

def euler (p q r s : ℕ) : FieldOp (Slot p q r s) :=
  ∑ u, (X u : Poly p q r s) • pderiv u

theorem euler_X (u : Slot p q r s) : euler p q r s (X u) = X u := by
  rw [euler,fields_sum,sum_eq_single u]
  · simp
  · intro v _ hv
    rw [Derivation.smul_apply,pderiv_X_of_ne (Ne.symm hv),smul_zero]
  · simp

theorem euler_coeff (f : Poly p q r s) (m) :
    coeff m (euler p q r s f) = (m.degree : ℂ) * coeff m f := by
  have he : euler p q r s f = ∑ i, move i i f := by
    rw [euler,fields_sum]
    exact sum_congr rfl fun i _ ↦ rfl
  rw [he,coeff_sum]
  change _ = ((m.sum (fun _ n ↦ n) : ℕ) : ℂ) * _
  rw [Finsupp.sum_fintype _ _ (by simp),Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun i _ ↦ coeff_move _ _ _

theorem degree_iff (f : Poly p q r s) (d : ℝ) :
    Homogeneous d f ↔ euler p q r s f = (d : ℂ) • f := by
  constructor
  · intro h
    ext m
    rw [euler_coeff,coeff_smul,smul_eq_mul]
    by_cases hm : m ∈ f.support
    · rw [← h m hm,Complex.ofReal_natCast]
    · simp [notMem_support_iff.mp hm]
  · intro h m hm
    have e := congrArg (coeff m) h
    rw [euler_coeff,coeff_smul,smul_eq_mul] at e
    exact_mod_cast mul_right_cancel₀ (mem_support_iff.mp hm) e

def plus (p q r s : ℕ) (a b : ℤ) : Action p q (Poly p q r s) :=
  shift a b (action (first r s True))

def minus (p q r s : ℕ) : Action p q (Poly p q r s) :=
  dualAction (action (first r s False))

theorem plus_apply (a b : ℤ) (i j : Index p q) (f : Poly p q r s) :
    plus p q r s a b i j f = first r s True i j f + scalar a b i j • f := rfl

theorem minus_apply (i j : Index p q) (f : Poly p q r s) :
    minus p q r s i j f = -first r s False j i f := rfl

theorem joint (p q r s : ℕ) (a b : ℤ) :
    Split.Mutual (plus p q r s a b) (minus p q r s) := by
  rintro i j h ⟨⟨k,l⟩,h'⟩ f
  change minus _ _ _ _ i j (plus _ _ _ _ a b k l f) =
    plus _ _ _ _ a b k l (minus _ _ _ _ i j f)
  rw [plus_apply,map_add,map_smul,minus_apply,plus_apply,minus_apply,map_neg]
  rw [row_commute k l j i h' h.symm]

theorem first_degree (i j : Index p q) (t : Prop) (f : Poly p q r s) :
    euler p q r s (first r s t i j f) = first r s t i j (euler p q r s f) := by
  apply commute_fields
  rintro ⟨u,v⟩
  rw [euler_X,first_X]
  split <;> simp [euler_X]

end Upq.Oscillator.Grid
end
