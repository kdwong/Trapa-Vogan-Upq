import Upq.Forms
import Upq.Reduction
import Upq.CompactTests

/-! # Section 20. Proof of the first-signature criterion -/

noncomputable section
open ClassicalFPP
namespace Upq

/-- Deduction of Theorem 1.1 from the opposition form criterion of Theorem 18.1. -/
theorem of_list_criterion
    (lists : ∀ R, Angular.Opposition.tests R → Angular.Opposition.positive R)
    {p q : ℕ} (G : UnitaryPair p q) : G.Theorem11 := by
  intro X hc hirr hint H τ hlow hmult hnorm
  constructor
  · exact G.firstTests_of_unitary X hc hirr H τ hlow.1 hnorm
  · intro tests
    apply G.unitary_of_no_negative X hirr H τ hlow.1 hnorm
    intro μ hneg
    let D : Datum := ⟨p, q, G, X, hc, hirr, hint, H, τ, hlow, hmult, hnorm⟩
    have bad : D.Bad μ := ⟨tests, hneg⟩
    obtain ⟨Z, hz, ν, hν, first, negative⟩ := D.reduce μ bad
    exact Z.compact_positive lists hz first ν hν negative

end Upq
