import Upq.CompactIntegral

/-! # The compact induction of the paired circle character -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {a : Axes p n}

/-- The dimension formula of compact Frobenius reciprocity. Restrict
the compact irreducible (1,L) to the paired circles and the residual
compact group, then take the multiplicity of (γ,1). -/
axiom External.inducedMultiplicity (ht : T.IsHarishChandra) {ev : T.V →ₗ[ℂ] ℂ}
    (hc : a.CompactInduction (G.units T) γ ev) (L : Space n) (δ : Angular.Weight n)
    (h : L.Simple δ) :
    G.multiplicity T (dominantLower p h.dominant) = Module.finrank ℂ (L.weight γ)

theorem Picture.reciprocity {C : Picture G T γ} (ht : T.IsHarishChandra)
    (hc : a.CompactInduction (G.units T) γ C.ev) (ha : C.Averaged) : C.Reciprocity where
  riesz _ hl S hs := riesz hc hl S hs
  lift _ hl x hx := lift hc hl x hx
  pairing _ hl _ _ _ _ hs hr := trace_integral ha ht hl hs hr
  multiplicity := External.inducedMultiplicity ht hc

end Upq
