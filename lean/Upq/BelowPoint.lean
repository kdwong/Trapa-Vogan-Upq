import Upq.BlockMoments
import Upq.SlopeBound
import Upq.LeadingDeletion

/-! # Lemma 12.1. Descent strictly below the lower endpoint -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {x : Row} {k : Fin (n+1)} {R : Rows} (F : L.HeadFace M x.γ)
    (hl : L.Rational) (hm : M.Rational) {p q : L.Bundle}

theorem below_transfer (ha : A.Presents D) (hs : (A.prepend x k).Presents R)
    (hb : AtMost x.γ D) {z : ℝ} (hz : z < x.v)
    (hp : A.Nonnegative L.defining) (hp' : (A.prepend x k).Nonnegative M.defining)
    (hq : (A.prepend x k).PolyNonnegative M z)
    (G : L.HeadFace M x.γ) (hL : L.Rational) (hM : M.Rational) :
    A.PolyNonnegative L z := by
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  have h := below_comparison G hL hM ha hs hb' hz
  exact h.positive (fun _ hu _ hv ↦ hermitian ha hL.defining hu hv)
    (fun _ hu _ hv ↦ polynomial_hermitian ha hL hu hv _)
    (fun _ hu _ hv ↦ HK_symmetric ha hL hu hv _) hp
    (fun _ hu hr ↦ polynomial_radical ha hL hu hr _)
    (fun s _ _ hu ↦ common_kernel ha hL hb z s hu)
    (fun _ hpos _ hu ↦ shifted_regular hs hM hp' hq hpos hu)

theorem front_subtract {δ : Weight n} (hd : Subtract A.γ δ)
    (hm : Antitone (frontWeight δ x.γ)) (k : Fin (n+1)) :
    Subtract (A.prepend x k).γ (frontWeight δ x.γ) := by
  obtain ⟨_,j,rfl⟩ := hd
  refine ⟨hm,j.succ,?_⟩
  rw [prepend_γ]
  funext i
  induction i using Fin.cases <;> simp [box,(Fin.succ_ne_zero j).symm]

end Order
namespace Opposition

theorem below_point {mixed} : (signs mixed).BelowPoint := by
  intro x D z hb ht' ht hz hp n A ha δ hd L hl
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  obtain ⟨k,hk⟩ := A.prepend_sorted x ha hb'
  obtain ⟨M,hm,⟨F⟩⟩ := hl.extendHead (hd.bounded ha hb)
  have hd' := Order.front_subtract (x := x) hd hm.dominant k
  exact Order.below_transfer ha hk hb (by exact_mod_cast hz)
    (first_auxiliary ht ha hd hl) (first_auxiliary ht' hk hd' hm)
    (hp _ hk _ hd' M hm) F hl.rational hm.rational

end Opposition
end Upq.Angular
