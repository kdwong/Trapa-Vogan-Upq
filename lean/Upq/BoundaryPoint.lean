import Upq.HighestSlope
import Upq.WeightImage
import Upq.UpperBound

/-! # The first possible singularity in Corollary 7.3 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Opposition
variable {a : ℤ} (ht : tests D) (ha : A.Presents D)
    (hb : AtMost (2*a) D) (he : auxiliary D a)
include ht ha hb

theorem boundary_le (hd : Subtract A.γ δ) (hl : L.Simple δ)
    {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ) :
    A.quadraticForm L a x ≤ A.quadraticForm L (a+1) x := by
  rw [← sub_nonneg,A.form_difference hx,add_sub_cancel_left,one_mul]
  apply le_trans _ (slope_bound ht ha hb hd hl hx _)
  rw [Int.cast_mul,Int.cast_ofNat,show (a:ℝ)+1+a-2*a-1=0 by ring,zero_mul]

include he

theorem boundary_preimage (hd : Subtract A.γ δ) (hl : L.Simple δ)
    {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (hk : ∀ i j, i < j → L.defining.E i j x = 0) :
    ∃ y ∈ L.defining.weight A.γ, A.H L.defining (A.P L (a+1) y) = A.H L.defining x := by
  apply Order.preimage_of_orthogonal ha hl.rational hx
  intro v hv h₁
  have hz : A.quadraticForm L (a+1) v = 0 := by simp [Order.quadraticForm,h₁]
  have hp : A.PolyNonnegative L a := he A ha δ hd L hl
  have h₀ := hp.null ha hl.rational hv
    (le_antisymm ((boundary_le ht ha hb hd hl hv).trans_eq hz) (hp _ hv))
  obtain ⟨c,hc,hdiff⟩ := Space.highest_increment hl hd ha hb hx hk
  have hh : ⟪A.H L.defining (A.P L (a+1) x - A.P L a x),v⟫_ℂ = 0 := by
    rw [map_sub,inner_sub_left,Order.polynomial_hermitian ha hl.rational hx hv,
      Order.polynomial_hermitian ha hl.rational hx hv,h₁,h₀,sub_self]
  rw [hdiff,map_smul,inner_smul_left,Complex.conj_ofReal] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')

theorem boundary_regular : A.Everywhere (a+1) := by
  rw [Order.everywhere_iff ha]
  intro δ hd L hl x hx hk
  exact boundary_preimage ht ha hb he hd hl hx hk

end Opposition
end Upq.Angular
