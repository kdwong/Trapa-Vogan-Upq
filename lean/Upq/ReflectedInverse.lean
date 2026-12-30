import Upq.ReflectedPoint
import Upq.InverseBound

/-! # The inverse estimate before evaluation of the diagonal coefficient -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Opposition
variable {b a : ℤ} {z : ℝ} (ht : tests D) (ha : A.Presents D)
    (hb : AtMost b D) (he : auxiliary D a)
    (hz : (a:ℝ) < z) (hc : (b:ℝ)+1 ≤ z+a)
include ht ha hb hz hc

theorem reflected_positive (hd : Subtract A.γ δ) (hl : L.Simple δ) :
    (A.restrictedP hl.rational z - A.restrictedP hl.rational a).IsPositive := by
  constructor
  · exact (Order.restrictedP_symm ha hl.rational z).sub
      (Order.restrictedP_symm ha hl.rational _)
  intro x
  rw [LinearMap.sub_apply,inner_sub_left]
  change 0 ≤ (⟪_,_⟫_ℂ - ⟪_,_⟫_ℂ).re
  rw [Complex.sub_re,sub_nonneg]
  exact reflected_le ht ha hb hz hc hd hl x.property

include he in
theorem reflected_inverse (hd : Subtract A.γ δ) (hl : L.Simple δ)
    {w y : L.Bundle} (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    (hy : y ∈ L.defining.weight A.γ) (hf : A.P L z y = w)
    {c : ℝ} (hpos : 0 < c) (hm : A.P L z w - A.P L a w = (c : ℂ) • w) :
    c * (⟪w,y⟫_ℂ).re ≤ (⟪w,w⟫_ℂ).re := by
  have hh := Order.fixes_highest ha hl.rational.defining hw hk
  apply Hermitian.inverse_bound (w := ⟨w,hw⟩) (y := ⟨y,hy⟩)
    (Q := A.restrictedP hl.rational z) hpos (reflected_positive ht ha hb hz hc hd hl)
  · intro x
    rw [LinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    exact sub_le_self _ (he A ha δ hd L hl x.val x.property)
  · apply Subtype.ext
    change A.H L.defining (A.P L z w) - A.H L.defining (A.P L a w) = _
    rw [← map_sub,hm,map_smul,hh]
    rfl
  · apply Subtype.ext
    change A.H L.defining (A.P L z y) = w
    rw [hf,hh]

end Opposition
end Upq.Angular
