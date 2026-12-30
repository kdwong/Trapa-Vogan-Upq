import Upq.RestrictedSlope
import Upq.ResidueScalar

/-! # The limiting scalar in Lemma 7.2 on a first auxiliary weight space -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
open Filter Topology

namespace Opposition

theorem first_residue_nonnegative {b : ℤ} {t : ℝ} (ht : tests D) (ha : A.Presents D)
    (hb : AtMost b D) (hd : Subtract A.γ δ) (hl : L.Simple δ)
    (hc : (b : ℝ)+1 < 2*t)
    {w : L.Bundle} (hw : w ∈ L.defining.weight A.γ)
    (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    {y : ℕ → L.Bundle} (hy : ∀ k, y k ∈ L.defining.weight A.γ)
    (he : ∀ k, A.P L (t + r k) (y k) = w) :
    ∃ (φ : ℕ → ℕ) (a : ℝ), StrictMono φ ∧
      Tendsto (fun k ↦ r (φ k) * (⟪w,y (φ k)⟫_ℂ).re) atTop (𝓝 a) ∧
      0 ≤ a ∧ (a = 0 ↔ ∃ x ∈ L.defining.weight A.γ,
        A.H L.defining (A.P L t x) = A.H L.defining w) := by
  let W : L.defining.weight A.γ := ⟨w,hw⟩
  let Y (k) : L.defining.weight A.γ := ⟨y k,hy k⟩
  have hs := Order.restrictedP_symm ha hl.rational t
  have hf := Order.fixes_highest ha hl.rational.defining hw hk
  have hf' : A.restricted hl.rational.defining W = W := Subtype.ext hf
  have ho (v) (hv : A.restricted hl.rational.defining v = 0) : ⟪W,v⟫_ℂ = 0 := by
    rw [← hf',Order.restricted_symm ha hl.rational.defining,hv,inner_zero_right]
  have hp (v) (hv : A.restricted hl.rational.defining v ≠ 0) :
      0 < (⟪A.derivative hl.rational t v,v⟫_ℂ).re := by
    change 0 < (⟪(A.derivative hl.rational t v).val,v.val⟫_ℂ).re
    rw [Order.derivative_apply]
    exact slope_positive ht ha hb hd hl v.property (fun h ↦ hv (Subtype.ext h)) hc
  obtain ⟨φ,a,hφ,hu,hnn,he'⟩ := Hermitian.residue_scalar_nonnegative (y := Y) hs
    (Order.restricted_kernel ha hl.rational t) (Order.derivative_kernel ha hl.rational t)
    ho hp hr hn (fun k ↦ by
      rw [A.restricted_taylor]
      apply Subtype.ext
      change A.H L.defining (A.P L (t+r k) (y k)) = w
      rw [he,hf])
  refine ⟨φ,a,hφ,hu,hnn,he'.trans ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨x,hx⟩ := orthogonal_range hs h
    exact ⟨x.val,x.property,(congrArg Subtype.val hx).trans hf.symm⟩
  · rintro ⟨x,hx,h⟩ v hv
    have h' : A.restrictedP hl.rational t ⟨x,hx⟩ = W := Subtype.ext (h.trans hf)
    rw [← h',hs,hv,inner_zero_right]

end Opposition
end Upq.Angular
