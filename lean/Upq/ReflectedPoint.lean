import Upq.UpperPoint

/-! # Regularity at and above the reflected point of Lemma 12.4 -/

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

theorem reflected_le (hd : Subtract A.γ δ) (hl : L.Simple δ)
    {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ) :
    A.quadraticForm L a x ≤ A.quadraticForm L z x := by
  rw [← sub_nonneg,A.form_difference hx]
  apply mul_nonneg (sub_nonneg.mpr hz.le)
  exact (mul_nonneg (by linarith : 0 ≤ z+a-b-1)
    (first_auxiliary ht ha hd hl x hx)).trans (slope_bound ht ha hb hd hl hx _)

include he in
theorem reflected_regular : A.Everywhere z := by
  apply (Order.everywhere_iff ha).mpr
  intro δ hd M hm x hx hk
  apply Order.preimage_of_orthogonal ha hm.rational hx
  intro v hv h₁
  have hz' : A.quadraticForm M z v = 0 := by simp [Order.quadraticForm,h₁]
  have hp : A.PolyNonnegative M a := he A ha δ hd M hm
  have h₀ := hp.null ha hm.rational hv
    (le_antisymm ((reflected_le ht ha hb hz hc hd hm hv).trans_eq hz') (hp _ hv))
  have hh : ⟪A.H M.defining (A.P M z x - A.P M a x),v⟫_ℂ = 0 := by
    rw [map_sub,inner_sub_left,Order.polynomial_hermitian ha hm.rational hx hv,
      Order.polynomial_hermitian ha hm.rational hx hv,h₁,h₀,sub_self]
  obtain ⟨k,hk',hs⟩ := Space.highest_slope hm hd ha.2.1 hx hk (z+a)
  have hδ : δ k ≤ b-1 := by
    rw [hk',Pi.sub_apply,box,if_pos rfl]
    have h : A.γ k ≤ b := hb _ (by rw [← ha.1]; exact Multiset.mem_map.mpr ⟨k,mem_univ k,rfl⟩)
    omega
  have hδ' : (δ k : ℝ) ≤ (b:ℝ)-1 := by exact_mod_cast hδ
  have he' : 0 < z+a-1-(δ k:ℝ)+k.val := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  rw [A.difference hx,hs,map_smul,map_smul,inner_smul_left,inner_smul_left,
    Complex.conj_ofReal,Complex.conj_ofReal] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hz).ne'))).resolve_left
      (Complex.ofReal_ne_zero.mpr he'.ne')

end Opposition
end Upq.Angular
