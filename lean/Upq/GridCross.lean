import Upq.GridMixedCasimir

/-! # The noncompact oscillator operators and the mixed Casimir element -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

def create (p q : ℕ) (a b : Index r s) : Module.End ℂ (Poly p q r s) :=
  ∑ i : Index p q, if sign i = sign a then
    LinearMap.mulLeft ℂ (X (i,a) * X (i,b)) else 0

def contract (p q : ℕ) (a b : Index r s) : Module.End ℂ (Poly p q r s) :=
  ∑ i : Index p q, if sign i = sign a then
    (pderiv (i,a)).toLinearMap.comp (pderiv (i,b)).toLinearMap else 0

def cross (p q : ℕ) (a b : Index r s) := create p q a b - contract p q b a

def mixedCasimir (p q r s : ℕ) : Module.End ℂ (Poly p q r s) :=
  ∑ a, ∑ b, if sign a ≠ sign b then (create p q a b).comp (contract p q a b) else 0

theorem create_apply (a b : Index r s) (f : Poly p q r s) :
    create p q a b f = ∑ i, if sign i = sign a then X (i,a) * X (i,b) * f else 0 := by
  rw [create,LinearMap.sum_apply]
  exact sum_congr rfl fun i _ ↦ by split <;> rfl

theorem contract_apply (a b : Index r s) (f : Poly p q r s) :
    contract p q a b f =
      ∑ i, if sign i = sign a then pderiv (i,a) (pderiv (i,b) f) else 0 := by
  rw [contract,LinearMap.sum_apply]
  exact sum_congr rfl fun i _ ↦ by split <;> rfl

def interaction (f : Poly p q r s) (i j : Index p q) (a b : Index r s) :=
  if sign i = sign j ∧ sign i = sign a ∧ sign i ≠ sign b
  then X (i,a) * X (i,b) * pderiv (j,a) (pderiv (j,b) f) else 0

theorem cross_interaction (f : Poly p q r s) (a b : Index r s) :
    (if sign a ≠ sign b then (create p q a b).comp (contract p q a b) else 0) f =
      ∑ i, ∑ j, interaction f i j a b := by
  by_cases h : sign a ≠ sign b
  · rw [if_pos h,LinearMap.comp_apply,create_apply,contract_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : sign i = sign a
    · rw [if_pos hi,mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases hj : sign j = sign a
      · rw [if_pos hj,interaction,if_pos (by grind)]
      · rw [if_neg hj,mul_zero,interaction,if_neg (by grind)]
    · simp [interaction,hi]
  · rw [if_neg h,LinearMap.zero_apply]
    symm
    exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ if_neg (by grind)

theorem first_apply (t : Prop) (i j : Index p q) (f : Poly p q r s) :
    first r s t i j f = ∑ a, if sign i = sign a ↔ t then move (i,a) (j,a) f else 0 := by
  rw [first,fields_sum]
  exact sum_congr rfl fun a _ ↦ by split <;> rfl

theorem first_interaction (f : Poly p q r s) (i j : Index p q) :
    (if sign i = sign j then first r s True i j (first r s False i j f) else 0) =
      ∑ a, ∑ b, interaction f i j a b := by
  by_cases h : sign i = sign j
  · rw [if_pos h,first_apply,first_apply]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : sign i = sign a
    · rw [if_pos (by simp [ha]),move,map_sum,mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb : sign i = sign b
      · simp [hb,interaction]
      have hn : (i,b) ≠ (j,a) := by grind
      rw [if_pos (by simp [hb]),interaction,if_pos ⟨h,ha,hb⟩,move,
        Derivation.leibniz,pderiv_X_of_ne hn,smul_zero,add_zero,smul_eq_mul,mul_assoc]
    · rw [if_neg (by simp [ha])]
      simp [interaction,ha]
  · simp [interaction,h]

end Upq.Oscillator.Grid
end
