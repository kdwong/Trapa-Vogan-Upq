import Upq.GridDerivations

/-! # Commutation of the compact differential operators -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Classical

theorem bracket (r s : ℕ) (t : Prop) (i j k l : Index p q)
    (h : sign i = sign j) (h' : sign k = sign l) :
    ⁅first r s t i j,first r s t k l⁆ =
      (if j = k then first r s t i l else 0) - (if i = l then first r s t k j else 0) := by
  apply derivation_ext
  rintro ⟨u,v⟩
  rw [Derivation.commutator_apply,Derivation.sub_apply]
  apply congrArg₂ (· - ·)
  all_goals
    simp only [first_X]
    split_ifs <;> simp [first_X] <;> grind

theorem commute_fields {σ : Type} (D E : FieldOp σ)
    (h : ∀ x, D (E (X x)) = E (D (X x))) (f) : D (E f) = E (D f) := by
  have he : ⁅D,E⁆ = 0 := by
    apply derivation_ext
    intro x
    rw [Derivation.commutator_apply,h,sub_self]
    rfl
  exact sub_eq_zero.mp ((Derivation.commutator_apply f).symm.trans (he ▸ rfl))

theorem row_commute (i j k l : Index p q) (h : sign i = sign j) (h' : sign k = sign l)
    (f : Poly p q r s) :
    first r s True i j (first r s False k l f) = first r s False k l (first r s True i j f) := by
  apply commute_fields
  rintro ⟨u,v⟩
  simp only [first_X]
  split_ifs <;> simp [first_X] <;> grind

theorem mixed (t a : Prop) (i j : Index p q) (k l : Index r s)
    (h : sign i = sign j) (h' : sign k = sign l) (f) :
    first r s t i j (second p q a k l f) = second p q a k l (first r s t i j f) := by
  apply commute_fields
  rintro ⟨u,v⟩
  simp only [first_X,second_X]
  split_ifs <;> simp [first_X,second_X] <;> grind

end Upq.Oscillator.Grid
end
