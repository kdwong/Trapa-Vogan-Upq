import Upq.GridGeneration

/-! # Interchanging the two members of a unitary dual pair -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

def transpose : Poly p q r s ≃ₗ[ℂ] Poly r s p q :=
  (renameEquiv ℂ (Equiv.prodComm _ _)).toLinearEquiv

theorem transpose_apply (f : Poly p q r s) : transpose f = rename Prod.swap f := rfl

theorem transpose_twice (f : Poly p q r s) : transpose (transpose f) = f :=
  transpose.symm_apply_apply _

theorem transpose_layer {d : ℝ} {f : Poly p q r s} :
    transpose f ∈ layer r s p q d ↔ f ∈ layer p q r s d := by
  rw [mem_layer,mem_layer]
  have h {i j k l : ℕ} {g : Poly i j k l} (hg : Homogeneous d g) :
      Homogeneous d (transpose g) := by
    intro m hm
    have hi : Function.Injective (Prod.swap : Slot i j k l → Slot k l i j) :=
      (Equiv.prodComm _ _).injective
    rw [transpose_apply,support_rename_of_injective hi] at hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    rw [Finsupp.degree_mapDomain]
    exact hg n hn
  exact ⟨fun hf ↦ by simpa only [transpose_twice] using h hf,fun hf ↦ h hf⟩

theorem transpose_move (f : Poly p q r s) (i j : Slot p q r s) :
    move i.swap j.swap (transpose f) = transpose (move i j f) := by
  have hi : Function.Injective (Prod.swap : Slot p q r s → Slot r s p q) :=
    (Equiv.prodComm _ _).injective
  rw [move,transpose_apply,pderiv_rename hi,move,transpose_apply,map_mul,rename_X]

theorem transpose_row (i j : Index p q) (f : Poly p q r s) :
    col i j (transpose f) = transpose (row i j f) := by
  rw [col,row,map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : sign i = sign a
  · rw [if_pos h,if_pos h.symm]
    exact transpose_move f (i,a) (j,a)
  · rw [if_neg h,if_neg (Ne.symm h),map_neg]
    exact congrArg Neg.neg (transpose_move f (j,a) (i,a))

end Upq.Oscillator.Grid
end
