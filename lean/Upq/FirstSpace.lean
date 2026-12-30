import Upq.FirstAdjoining
import Upq.FirstEquivalence
import Upq.SplitHead

/-! # The summands of the first auxiliary tensor after adjoining a row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem subtract_zero (hs : B.Presents D) (hm : M.Simple (B.γ - box 0)) :
    B.Nonnegative M.defining := by
  obtain ⟨U,hu⟩ := (Space.External.pieri hm).1
  intro v hv
  obtain ⟨w,hw,rfl⟩ := U.expand hv
  rw [U.opposition_pair hm.rational.defining,Complex.re_sum]
  apply sum_nonneg
  intro i _
  by_cases h : w i = 0
  · simp [h]
  obtain ⟨_,j,he⟩ := hu.1 i
  have hj := (U.simple i).first_change he (hw i) h
  have h₁ := U.simple i
  rw [le_antisymm hj (Fin.zero_le _),sub_add_cancel] at he
  rw [he] at h₁
  exact same_positive hs h₁ _ (hw i)

theorem first_space (ha : A.Presents D) (hs : (A.prepend x k).Presents (x ::ₘ D))
    (he : Extreme x D) (hb : AtMost x.γ D) (hp : Opposition.positive D)
    (hv : Opposition.auxiliary D (x.v+1)) {ε : Weight (n+1)}
    (hd : Subtract (A.prepend x k).γ ε) (hm : M.Simple ε) :
    (A.prepend x k).Nonnegative M.defining := by
  obtain ⟨hδ,i,rfl⟩ := hd
  induction i using Fin.cases with
  | zero => exact subtract_zero hs hm
  | succ j =>
    let δ := A.γ - box j
    have heq : (A.prepend x k).γ - box j.succ = frontWeight δ x.γ := by
      rw [prepend_γ]
      funext i
      induction i using Fin.cases <;> simp [δ,box,(Fin.succ_ne_zero j).symm]
    rw [heq] at hm hδ
    have hd : Subtract A.γ δ := by
      refine ⟨?_,j,rfl⟩
      intro i l hil
      simpa only [front_old] using hδ (Fin.succ_le_succ_iff.mpr hil)
    obtain ⟨L,hl⟩ := Space.External.simple hd.1
    obtain ⟨F⟩ := hl.headFace hm
    apply (first_adjoining ha hb hs F hl hm he hp).mpr
    simpa only [Int.cast_add,Int.cast_one] using hv A ha δ hd L hl

end Order
end Upq.Angular
