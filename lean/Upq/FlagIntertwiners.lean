import Upq.CompactReciprocity
import Upq.OppositionForm
import Upq.PrincipalQuotient

/-! # External inputs for individual rank-one groups

See External/PrincipalSeries.md for the conventions. The assertion
below gives a compact picture, its probability integral and Lie actions
for the various inducing orders. Its maps are elementary unnormalized
rank-one intertwiners. No product is specified. -/

noncomputable section
open ClassicalFPP
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Angular.Weight n} {A : Order n}

/-- Compact integral for normalized induction and induction in stages,
Knapp–Stein meromorphic rank-one intertwiners, the plane beta integral
of Garrett §2 and the elementary null-cone transitions of Howe–Tan §4.
A nonzero leading Laurent coefficient is used at each specialization. -/
axiom External.flagIntertwiners (F : G.Flag T γ A.ν A.σ) :
    ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Averaged ∧
      ∃ π : Picture.Actions G T, C.Family A π

theorem UnitaryPair.Flag.picture (F : G.Flag T γ A.ν A.σ) :
    ∃ C : Picture G T γ, C.ev = F.ev ∧ C.Reciprocity ∧
      ∃ π : Picture.Actions G T, C.Family A π := by
  obtain ⟨C,he,ha,π,hf⟩ := External.flagIntertwiners (A := A) F
  exact ⟨C,he,Picture.reciprocity F.hc (a := F.a) (by rw [he]; exact F.compact) ha,π,hf⟩

theorem Picture.occurs {C : Picture G T γ} (hc : C.Reciprocity) (ht : T.IsHarishChandra)
    (h : Antitone γ) : G.Occurs T (dominantLower p h) := by
  rw [G.occurs_iff_positive T ht,G.mult_eq T ht,Picture.line hc ht h]
  exact Nat.one_pos

end Upq
