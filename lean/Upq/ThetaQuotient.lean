import Upq.ThetaSigns

/-! # The algebraic implication of Proposition 3.1 used in Section 4 -/

noncomputable section
open ClassicalFPP
namespace Upq

namespace Datum
variable (D : Datum)

/-- The desired ranks and sign properties of the simple quotient. -/
def Transport (μ : D.Weight) (a b : ℤ) : Prop :=
  ∃ Y : Datum, D.p + D.q ≤ Y.p ∧ D.p + D.q ≤ Y.q ∧ (Y.p : ℤ) - Y.q = a - b ∧
    Y.τ.val = phi Y.p Y.q a b D.τ.val ∧ Y.Bad (liftType Y.p Y.q a b μ)

end Datum

namespace ThetaStage
variable {r s : ℕ} {D : Datum} {a b : ℤ} (L : ThetaStage D a b r s)
  (H : L.G.Form L.T) {S : Finset (Index D.p D.q)} {μ : D.Weight}

structure Signs (μ : D.Weight) : Prop where
  initial : Sesqui.Positive (L.pull H (Shape.ofWeight a b D.τ))
  first : ∀ Q ∈ (Shape.ofWeight a b D.τ).neighbors, Sesqui.Positive (L.pull H Q)
  negative : Sesqui.NegativeSquare (L.pull H (Shape.ofWeight a b μ))

theorem transport (h : L.Spectrum) (ht : L.Correspondence) (hc : D.Cut S)
    (hsep : Separates D.τ.val S a b) (hr : 3*(D.p+D.q) ≤ r) (hs : 3*(D.p+D.q) ≤ s)
    (hd : (r : ℤ)-s = a-b) (hsg : L.Signs H μ) : D.Transport μ a b := by
  have hr0 : D.p + D.q ≤ r := by omega
  have hs0 : D.p + D.q ≤ s := by omega
  let τ := liftType r s a b D.τ
  obtain ⟨Y⟩ := L.simple_of_negative H (Q := Shape.ofWeight a b μ) h hsg.negative
  have hsurv : ∀ Z : L.G.SimpleQuotient L.T, L.G.Occurs Z.Y τ :=
    L.minimal_degree ht hc hsep
  have hτ := hsurv Y
  have hl := L.lifted_line h hc hsep (Y.occurs h.hc hτ)
  have hk := Y.kernel_in_radical h.hc H hsurv hl
  obtain ⟨B,he⟩ := Y.descend H hk
  have hn : L.G.PositiveAt Y.Y B τ := L.positive H (Q := Shape.ofWeight a b D.τ) Y B he h hτ hsg.initial
  have htest : L.G.FirstTests Y.Y B τ := by
    intro η hη
    apply (L.G.nonnegative_iff Y.Y B η).mpr
    intro hneg
    have ho := L.G.occurs_of_negative Y.Y B hneg
    obtain ⟨Q,rfl⟩ := h.cover η (Y.occurs h.hc ho)
    have hx := hsg.first Q ⟨r,s,hr0,hs0,hη⟩
    exact (L.G.nonnegative_iff Y.Y B _).mp (L.nonnegative H Y B he h hx) hneg
  let Z : Datum := ⟨r,s,L.G,Y.Y,Y.hc,Y.simple,L.integral ht hr0 hd Y,
    B,τ,L.lowest h hc hsep hr hs hd Y hτ,Y.quotient_line hτ hl,hn⟩
  exact ⟨Z,hr0,hs0,hd,rfl,htest,
    L.negative H (Q := Shape.ofWeight a b μ) Y B he h hsg.negative⟩

end ThetaStage
end Upq
