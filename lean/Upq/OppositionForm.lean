import Upq.OppositionPairing
import Upq.CompactComparison

/-! # Proposition 5.3 on the simple quotient

The simple quotient is taken in the radial order. The comparison scalar
is independent of the compact module on which the trace is tested. -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace
namespace Upq
open Angular

/-- The highest weight has multiplicity one in its irreducible GL(n)
module. This is the ordinary finite-dimensional highest weight theorem. -/
axiom Angular.Space.External.highestLine {n} {L : Space n} {γ : Angular.Weight n}
    (h : L.Simple γ) : Module.finrank ℂ (L.weight γ) = 1

namespace Picture
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} {C : Picture G T γ} {π : Actions G T}
  {A : Order n} {D : Rows} {ha : Antitone γ}

theorem line (hc : C.Reciprocity) (ht : T.IsHarishChandra) (h : Antitone γ) :
    Module.finrank ℂ (G.hw T (dominantLower p h)) = 1 := by
  obtain ⟨L,hl⟩ := Angular.Space.External.simple h
  rw [← G.mult_eq T ht,hc.multiplicity L γ hl,Angular.Space.External.highestLine hl]

theorem Family.proportional (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |γ i| ≤ ((p-n : ℕ) : ℤ)) (hp : A.Presents D)
    (ht : T.IsHarishChandra) (Y : G.SimpleQuotient T)
    (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p ha))
    (H : G.Form Y.Y) (hn : G.PositiveAt Y.Y H (dominantLower p ha)) :
    ∃ J, C.OnWeights J A.word ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x y, C.Pair J x y = (r : ℂ) * H.toForm (Y.map x) (Y.map y) := by
  obtain ⟨J,hj,hw⟩ := hf.pairing hc hb hp
  obtain ⟨L,hl⟩ := Angular.Space.External.simple ha
  obtain ⟨S,hS,hpos,hre⟩ := hw.normalization hc hl (fun c h ↦ (A.regular hp c h).1)
  exact ⟨J,hw,Y.positive_scalar ht hl hs (line hc ht ha) H hn hj S hS hpos hre⟩

theorem Family.comparison (hf : C.Family A π) (hc : C.Reciprocity)
    (hb : ∀ i, |γ i| ≤ ((p-n : ℕ) : ℤ)) (hp : A.Presents D)
    (ht : T.IsHarishChandra) (Y : G.SimpleQuotient T)
    (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y (dominantLower p ha))
    (H : G.Form Y.Y) (hn : G.PositiveAt Y.Y H (dominantLower p ha))
    {L : Space n} {δ : Angular.Weight n} (hl : L.Simple δ) :
    G.NonnegativeAt Y.Y H (dominantLower p hl.dominant) ↔ A.AtCharacter L γ := by
  obtain ⟨J,hw,r,hr,he⟩ := hf.proportional hc hb hp ht Y hs H hn
  exact (G.trace_iff Y.Y Y.hc H hl).symm.trans
    ((Y.trace_pullback H hr he L).trans (hw.test hc hl.rational))

end Picture
end Upq
