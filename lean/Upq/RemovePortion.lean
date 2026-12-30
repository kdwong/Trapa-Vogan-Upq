import Upq.EndpointTransfer
import Upq.SlopeBound
import Upq.DeletionTests

/-! # Lemma 11.2, the endpoint inequality for a consecutive portion -/

noncomputable section
open Multiset
namespace Upq.Angular.Opposition
variable {D : Rows} {b a : ℤ}

/-- One endpoint can be removed without a sign assumption on H. -/
theorem remove_head {x : Row} (hb : AtMost x.γ D)
    (he : x.u = a ∧ x.v = x.γ-a ∨ x.u = x.γ-a ∧ x.v = a)
    (hp : auxiliary (x ::ₘ D) a) : auxiliary D (a+1) := by
  intro n A ha δ hd L hl
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  obtain ⟨k,hk⟩ := A.prepend_sorted x ha hb'
  obtain ⟨M,hm,⟨F⟩⟩ := hl.extendHead (hd.bounded ha hb)
  have hd' : Subtract (A.prepend x k).γ (frontWeight δ x.γ) := by
    obtain ⟨_,j,rfl⟩ := hd
    refine ⟨hm.dominant,j.succ,?_⟩
    rw [Order.prepend_γ]
    funext i
    induction i using Fin.cases <;> simp [box,(Fin.succ_ne_zero j).symm]
  rw [Int.cast_add,Int.cast_one]
  exact Order.endpoint_transfer F hl.rational hm.rational ha hk hb he
    (hp _ hk _ hd' M hm)

theorem remove_endpoints (hb : AtMost b D) {g : ℕ}
    (hp : auxiliary (portion b a g + D) a) : auxiliary D (a+g) := by
  induction g generalizing a with
  | zero =>
    simp only [portion,zero_add,Nat.cast_zero,add_zero] at hp ⊢
    exact hp
  | succ g ih =>
    rw [portion,cons_add] at hp
    have ht : AtMost (slot b a).γ (portion b (a+1) g + D) := by
      rw [slot_γ,atMost_add]
      exact ⟨fun y hy ↦ (portion_uniform b (a+1) g y hy).le,hb⟩
    have he : (slot b a).u = a ∧ (slot b a).v = (slot b a).γ-a ∨
        (slot b a).u = (slot b a).γ-a ∧ (slot b a).v = a := by
      rw [slot_γ]
      rcases le_total a (b-a) with h|h
      · exact .inr ⟨max_eq_right h,min_eq_left h⟩
      · exact .inl ⟨max_eq_left h,min_eq_right h⟩
    rw [show a+↑(g+1 : ℕ) = a+1+g by omega]
    apply ih
    exact remove_head ht he hp

theorem remove_portion {mixed} : (signs mixed).RemovePortion :=
  fun hb _ hp ↦ remove_endpoints hb hp

end Upq.Angular.Opposition
