import Upq.CrossTerms

/-! # The two contributions of the upper compact block -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
namespace Contractions
variable (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
include h hv

theorem cross (i j k l : Fin n) (a b : Fin p) :
    commutator (term E i j a) (term E k l b) v =
      (if j = k then term E i l a v else 0) - (if i = l then term E k j b v else 0) +
      (if a = b then term E k j a (Axes.D E i l v) - Axes.D E k j (term E i l a v) else 0) := by
  have h₁ : commutator (left E i a) (left E k b) = 0 := by simp [left,unit_bracket h]
  have h₂ : commutator (right E a j) (right E b l) = 0 := by simp [right,unit_bracket h]
  have h₃ := correct h i j k l a v
  unfold term
  rw [products h₁ h₂,LinearMap.add_apply]
  simp only [left,right,Axes.D,term,unit_bracket h,Sum.inl.injEq,Sum.inr.injEq,
    Module.End.mul_apply,LinearMap.sub_apply,map_sub] at h₃ ⊢
  by_cases he : a = b
  · subst b
    simp only [if_true]
    rw [← h₃]
    split_ifs <;> simp [Axes.upper_B_apply _ _ _ h hv] <;> abel
  · simp only [if_neg he,LinearMap.zero_apply,map_zero,sub_zero,zero_sub,add_zero]
    split_ifs <;> simp [Axes.upper_B_apply _ _ _ h hv]
    abel

end Contractions
end Upq
