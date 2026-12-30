import Upq.Containment

/-! # Section 3.6. Contributions to the first lifted types

The coordinatewise intersection of the diagrams gives a direct form of
the argument in (22)–(23). Only the partition containments of Lemma 3.2
are needed for the support calculation. -/

noncomputable section
open ClassicalFPP Finset
namespace Upq.Datum
variable (D : Datum)

/-- A possible contribution to a first lifted type is either unchanged,
at distance one, or obtained by the two successive transfers of Lemma 2.1. -/
theorem first_contribution {a b : ℤ} {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    (hsep : Separates D.τ.val S a b) {r s : ℕ} (hr : D.p + D.q ≤ r) (hs : D.p + D.q ≤ s)
    {η : UnitaryWeight r s} (hη : First (phi r s a b D.τ.val) η)
    (θ : D.Weight) (ho : D.G.Occurs D.X θ)
    (h : Contained 0 (D.q-D.p) (phi r s a b θ.val) η) :
    θ = D.τ ∨ First D.τ.val θ.val ∨
    ∃ (ζ : D.Weight) (i j k l : Index D.p D.q), i ∈ S ∧ j ∉ S ∧ k ∈ S ∧ l ∉ S ∧
      ζ.val = transfer D.τ.val j i ∧ θ.val = transfer ζ.val k l := by
  let ζ := intersection a b D.τ θ
  obtain ⟨u,v,huv,hη'⟩ := hη.as_transfer
  obtain ⟨h₁,h₂⟩ := outward_gains hr hs D.τ θ h
  rw [hη'] at h₁ h₂
  have h₃ : gain θ.val ζ.val ≤ 1 := h₁.trans_eq (gain_transfer _ huv).1
  have h₄ : gain ζ.val θ.val ≤ 1 := h₂.trans_eq (gain_transfer _ huv).2
  have hd : sumOn D.τ.val S - sumOn ζ.val S = gain D.τ.val ζ.val :=
    intersection_deficit hsep θ
  have h₅ : gain D.τ.val ζ.val ≤ gain θ.val ζ.val := by
    linarith [hc θ ho, sumOn_le_gain θ.val ζ.val S]
  have h₆ : gain D.τ.val θ.val = gain D.τ.val ζ.val + gain ζ.val θ.val :=
    gain_intersection a b D.τ θ
  have ht := D.G.total_eq D.X (μ := θ) (τ := D.τ) D.integral ho D.lowest.1
  have hbal : gain θ.val D.τ.val = gain D.τ.val θ.val := by
    linarith [gain_sub θ.val D.τ.val]
  obtain ⟨n, hn⟩ := gain_integral D.τ θ
  have h0 : 0 ≤ n := by
    exact_mod_cast (show (0 : ℝ) ≤ n by rw [← hn]; exact gain_nonneg _ _)
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with hn'|hn'|hn'
  · have hg : gain D.τ.val θ.val = 0 := by simp [hn, hn']
    exact .inl (Subtype.ext (gain_zero (hbal.trans hg) hg))
  · have hg : gain D.τ.val θ.val = 1 := by simp [hn, hn']
    exact .inr (.inl ((D.first_iff ho).mpr ((gain_eq_delta ht).symm.trans (hbal.trans hg))))
  have hge : (2 : ℝ) ≤ n := by exact_mod_cast hn'
  have hτζ : gain D.τ.val ζ.val = 1 := by linarith
  have hζθ : gain ζ.val θ.val = 1 := by linarith
  have hθζ : gain θ.val ζ.val = 1 := by linarith
  have hζτ : gain ζ.val D.τ.val = 1 := by
    linarith [gain_sub ζ.val D.τ.val, gain_sub θ.val ζ.val]
  obtain ⟨j,i,_,hz⟩ := transfer_of_gains (μ := ζ) (τ := D.τ) hζτ hτζ
  obtain ⟨k,l,_,he⟩ := transfer_of_gains (μ := θ) (τ := ζ) hθζ hζθ
  obtain ⟨_,hk,hl⟩ := D.deficit_one hc ho he (by linarith)
  refine .inr (.inr ⟨ζ,i,j,k,l,?_,?_,hk,hl,hz,he⟩)
  all_goals
    rw [hτζ, hz, sumOn_transfer] at hd
    split_ifs at hd <;> first | assumption | linarith

/-- The assertion of Lemma 2.1 as used here. The intermediate type is
assumed dominant. Dominance of the two single changes follows separately. -/
def DoubleTransfer : Prop :=
  ∀ (X : Datum) (S : Finset (Index X.p X.q)), X.Cut S → X.G.FirstTests X.X X.H X.τ →
    ∀ (ζ θ : X.Weight) (i j k l : Index X.p X.q), i ∈ S → j ∉ S → k ∈ S → l ∉ S →
      ζ.val = transfer X.τ.val j i → θ.val = transfer ζ.val k l → X.G.NonnegativeAt X.X X.H θ

theorem contribution_nonnegative (comparison : DoubleTransfer)
    {a b : ℤ} {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    (hsep : Separates D.τ.val S a b) (ht : D.G.FirstTests D.X D.H D.τ)
    {r s : ℕ} (hr : D.p + D.q ≤ r) (hs : D.p + D.q ≤ s)
    {η : UnitaryWeight r s} (hη : First (phi r s a b D.τ.val) η)
    (θ : D.Weight) (ho : D.G.Occurs D.X θ)
    (h : Contained 0 (D.q-D.p) (phi r s a b θ.val) η) : D.G.NonnegativeAt D.X D.H θ := by
  rcases D.first_contribution hc hsep hr hs hη θ ho h with
    rfl | hfirst | ⟨ζ,i,j,k,l,hi,hj,hk,hl,hz,he⟩
  · intro v hv
    by_cases h0 : v = 0
    · simp [h0]
    · exact (D.norm _ hv h0).le
  · exact ht θ hfirst
  · exact comparison D S hc ht ζ θ i j k l hi hj hk hl hz he

end Upq.Datum
