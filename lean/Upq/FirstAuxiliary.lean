import Upq.DominanceBox
import Upq.OrthogonalOpposition

/-! # The first compact tests imply nonnegativity on the first auxiliary spaces -/

noncomputable section
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {D : Rows} {A : Order n} {L : Space n} {δ β : Weight n}

theorem Order.same_positive (ha : A.Presents D) (hl : L.Simple A.γ) :
    A.Nonnegative L := by
  intro x hx
  rw [Order.H,A.operator_eq,Space.highest_product hl.rational ha.2.1 hx
    (hl.kill_highest hx) _ (fun c h ↦ (A.regular ha c h).1)]
  exact inner_self_nonneg (𝕜 := ℂ) (x := x)

namespace Opposition
variable (ht : tests D) (ha : A.Presents D)
include ht ha

theorem first_summand (hd : Subtract A.γ δ) (hb : AddBox δ β) (hl : L.Simple β) :
    A.Nonnegative L := by
  intro x hx
  by_cases h : x = 0
  · simp [h]
  rcases hl.first_or_same hd hb hx h with hf|hf
  · exact ht A ha β hf L hl x hx
  · subst β
    exact Order.same_positive ha hl x hx

theorem first_auxiliary (hd : Subtract A.γ δ) (hl : L.Simple δ) :
    A.Nonnegative L.defining := by
  obtain ⟨U,hu⟩ := (Space.External.pieri hl).1
  intro x hx
  obtain ⟨v,hv,rfl⟩ := U.expand hx
  rw [U.opposition_pair hl.rational.defining,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ first_summand ht ha hd (hu.1 i) (U.simple i) _ (hv i)

end Opposition
end Upq.Angular
