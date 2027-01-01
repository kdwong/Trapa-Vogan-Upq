import Upq.GridNormal

/-! # Canonical commutation relations for signed polynomial coordinates -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

variable (i k : Index p q) (j l : Index r s) (u : Poly p q r s)

theorem creators : creator i j (creator k l u) = creator k l (creator i j u) := by
  by_cases he : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  unfold creator
  split_ifs <;> simp [pderiv_X_of_ne he,pderiv_X_of_ne (Ne.symm he),
    mul_left_comm,commute u (k,l) (i,j)]

theorem annihilators :
    annihilator i j (annihilator k l u) = annihilator k l (annihilator i j u) := by
  by_cases he : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  unfold annihilator
  split_ifs <;> simp [pderiv_X_of_ne he,pderiv_X_of_ne (Ne.symm he),
    mul_left_comm,commute u (k,l) (i,j)]

theorem canonical :
    annihilator i j (creator k l u) = creator k l (annihilator i j u) +
      (if i = k ∧ j = l then (sign i * sign j) • u else 0) := by
  by_cases he : (i,j) = (k,l)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    by_cases h : sign i = sign j
    · simp [annihilator,creator,h,sign_sq,add_comm]
    rw [sign_mismatch h]
    simp [annihilator,creator,h,add_comm]
  rw [if_neg (show ¬ (i = k ∧ j = l) by simpa using he),add_zero]
  unfold creator annihilator
  split_ifs <;> simp [pderiv_X_of_ne he,pderiv_X_of_ne (Ne.symm he),
    mul_left_comm,commute u (k,l) (i,j)]

theorem transpose_creator :
    creator j i (transpose u) = transpose (creator i j u) := by
  have ht : Function.Injective (Prod.swap : Slot p q r s → Slot r s p q) :=
    (Equiv.prodComm _ _).injective
  by_cases h : sign i = sign j
  · rw [creator,creator,if_pos h,if_pos h.symm]
    simp [transpose_apply]
  rw [creator,creator,if_neg h,if_neg (Ne.symm h)]
  simpa only [transpose_apply,LinearMap.neg_apply,Derivation.coeFn_coe,map_neg] using!
    congrArg Neg.neg (pderiv_rename ht (i,j) u)

theorem transpose_annihilator :
    annihilator j i (transpose u) = transpose (annihilator i j u) := by
  have ht : Function.Injective (Prod.swap : Slot p q r s → Slot r s p q) :=
    (Equiv.prodComm _ _).injective
  by_cases h : sign i = sign j
  · rw [annihilator,annihilator,if_pos h,if_pos h.symm]
    exact pderiv_rename ht (i,j) u
  simp only [annihilator,if_neg h,if_neg (Ne.symm h),transpose_apply,LinearMap.neg_apply,
    LinearMap.mulLeft_apply,map_neg,map_mul,rename_X]
  rfl

end Upq.Oscillator.Grid
end
