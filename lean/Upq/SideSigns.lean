import Upq.SidePolynomial
import Upq.DeleteFirst

/-! # Positivity before passing to the tensor product -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Interlacing Hermitian
variable {n : ℕ} {A : Order n} {L : Space n} {δ : Weight n} {D : Rows} {c : ℤ}
  (ha : A.Presents D) (hd : Subtract A.γ δ) (hl : L.Simple δ)
include ha hd hl

theorem casimir_positive (hb : AtMost c D) : (A.weightCasimir hl.rational c).IsPositive := by
  obtain ⟨M,hm,⟨F⟩⟩ := hl.extendHead (hd.bounded ha hb)
  refine ⟨(fun p q ↦ Space.K_symmetric hl.rational c p.val q.val),fun p ↦ ?_⟩
  have h : 0 ≤ (⟪F.pair p.val 0,F.pair p.val 0⟫_ℂ).re :=
    inner_self_nonneg (𝕜 := ℂ) (x := F.pair p.val 0)
  rw [F.pair_inner hm.rational,inner_zero_left,add_zero] at h
  exact h

theorem casimir_strict (hb : Below c D) : ((A.side hl.rational c).cas - 1).IsPositive := by
  have h : AtMost (c-1) D := by
    intro y hy
    have e := hb y hy
    omega
  have he : (A.side hl.rational c).cas - 1 = A.weightCasimir hl.rational (c-1) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change L.K c x.val - x.val = L.K (c-1) x.val
    rw [Space.K_apply,Space.K_apply,Int.cast_sub,Int.cast_one,sub_smul,one_smul]
    abel
  rw [he]
  exact casimir_positive ha hd hl h

theorem side_signs {r : ℝ} (hb : AtMost c D) (hp : A.Nonnegative L.defining)
    (hq : A.PolyNonnegative L (1+(c:ℝ)/2-r)) :
    (A.side hl.rational c).Signs (A.restricted hl.rational.defining) r := by
  have hc := casimir_positive ha hd hl hb
  have hh := hp.psd ha hl.rational.defining
  refine ⟨hh,hc,positive_product hh hc ?_,?_⟩
  · exact fun u v ↦ restrictedHK_symm ha hl.rational c u v
  · rw [side_poly]
    exact ⟨fun u v ↦ restrictedP_symm ha hl.rational _ u v,fun u ↦ hq u.val u.property⟩

end Upq.Angular.Order
