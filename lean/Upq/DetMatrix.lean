import Upq.DetOrder

/-! # The determinant block calculation of Lemma 17.1 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace DetOrder
variable (Y : DetOrder A B g a b)
variable (X : SignedMap A Y.σ Y.u Y.v) {x : M.Bundle}

theorem matrix (hm : M.Rational) (hx : x ∈ M.defining.weight A.γ)
    (h : (A.reorder Y.σ).blockHighest g M.defining x) (z : ℝ) :
    M.restrictBundle Y.S.head ((A.reorder Y.σ).oriented M Y.u Y.v z x) =
      ((z-(a-b) : ℝ) : ℂ) • (((z+a+g : ℝ) : ℂ) • M.restrictBundle Y.S.head x -
        Y.S.R M (M.restrictBundle Y.S.old x)) ∧
    M.restrictBundle Y.S.old ((A.reorder Y.σ).oriented M Y.u Y.v z x) =
      B.P (M.subrank Y.S.old) z (M.restrictBundle Y.S.old x) -
        Y.S.T M (((z+a+g : ℝ) : ℂ) • M.restrictBundle Y.S.head x -
        Y.S.R M (M.restrictBundle Y.S.old x)) := by
  have he := Y.S.head_up hm hx h (fun i j ↦ (Y.character i).trans (Y.character j).symm) Y.first_v z
  have hh := highest_up hm Y.successive (v := Y.v) (by rw [Y.endpoints.sum]; exact hx) h z
  push_cast
  rw [← he,Y.S.tail_product Y.rest_u Y.rest_v]
  refine ⟨?_,rfl⟩
  apply (M.subrank Y.S.head).bundle_ext
  intro i
  rw [oriented,Module.End.mul_apply,restrictBundle_apply,map_smul,restrictBundle_apply,
    block_scalar Y.successive hh (Y.S.initial i)]
  push_cast
  rfl

theorem old_radical (hb : B.Presents D) (hm : M.Rational)
    (hx : x ∈ M.defining.weight A.γ) (h : (A.reorder Y.σ).blockHighest g M.defining x)
    (h₀ : B.H (M.defining.subrank Y.S.old) x = 0) (z : ℝ) :
    B.H (M.defining.subrank Y.S.old) ((A.reorder Y.σ).oriented M Y.u Y.v z x) = 0 := by
  rw [Y.S.H_zero hm] at h₀ ⊢
  obtain ⟨he,hf⟩ := Y.matrix hm hx h z
  rw [he,hf,map_smul,map_sub,map_sub,Y.S.HT hm,
    map_smul,Y.S.FR hm,h₀.1,h₀.2,
    polynomial_radical hb (hm.subrank Y.S.inj_old) (Y.S.wt_defining hx).2 h₀.2]
  simp [Y.S.FR hm,h₀.1,h₀.2]

end DetOrder
end Upq.Angular.Order
