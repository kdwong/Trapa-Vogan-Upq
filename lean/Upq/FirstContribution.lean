import Upq.DoubleTransfer

/-! # Positivity of each original type contributing at a first lifted type -/

noncomputable section
open ClassicalFPP
namespace Upq.Datum
variable (D : Datum)

theorem positive_of_nonnegative (θ : D.Weight) (h : D.G.NonnegativeAt D.X D.H θ) :
    D.G.PositiveAt D.X D.H θ :=
  D.G.positive_at D.X D.H
    (D.G.nondegenerate D.X D.irr D.H D.lowest.1 D.norm) θ h

/-- Lemma 2.1 in the positive-definite formulation. -/
theorem double_positive {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    (ht : D.G.FirstTests D.X D.H D.τ) (ζ θ : D.Weight) (i j k l : Index D.p D.q)
    (hi : i ∈ S) (hj : j ∉ S) (hk : k ∈ S) (hl : l ∉ S)
    (hz : ζ.val = transfer D.τ.val j i) (he : θ.val = transfer ζ.val k l) :
    D.G.PositiveAt D.X D.H θ :=
  D.positive_of_nonnegative θ (double_transfer D S hc ht ζ θ i j k l hi hj hk hl hz he)

/-- The implication used in Section 3.6, for the two partition containments. -/
theorem contribution_positive {a b : ℤ} {S : Finset (Index D.p D.q)} (hc : D.Cut S)
    (hsep : Separates D.τ.val S a b) (ht : D.G.FirstTests D.X D.H D.τ)
    {r s : ℕ} (hr : D.p + D.q ≤ r) (hs : D.p + D.q ≤ s)
    {η : UnitaryWeight r s} (hη : First (phi r s a b D.τ.val) η)
    (θ : D.Weight) (ho : D.G.Occurs D.X θ)
    (h : Contained 0 (D.q-D.p) (phi r s a b θ.val) η) :
    D.G.PositiveAt D.X D.H θ :=
  D.positive_of_nonnegative θ
    (D.contribution_nonnegative double_transfer hc hsep ht hr hs hη θ ho h)

end Upq.Datum
