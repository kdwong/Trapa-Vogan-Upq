import Upq.Aq.FactorCentral
import Upq.Aq.ShiftedOccurrence
import Upq.Aq.WeaklyFair
import Upq.Aq.ExactInduction
import Upq.Aq.TypeDetection
import Upq.Aq.StandardSpectrum

/-! # Middle-degree induction of a subquotient of a finite length product -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq
open Upq.Aq.Blocks
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}
  {F : Factors P} {W Z : Representations.{0} P.pair}

/-- Knapp–Vogan, Theorem 0.50(a). Vanishing outside the middle
degree for a finite length module in the weakly good range. -/
axiom External.weaklyGoodVanishing (ht : P.ThetaStable) (hw : F.WeaklyGood Z) :
    Concentrated P Z

/-- A single simple constituent carrying the desired compact type
occurs in both induced modules. Neither module is required to be
irreducible. -/
theorem Blocks.Factors.induce_type (ht : P.ThetaStable) (hw : F.WeaklyGood W)
    (hi : Z.IsIrreducible) (hz : Z.IsSubquotient W) {ξ : F.Types} {μ : Dominant p q} (ho : F.Occurs Z ξ)
    (hs : F.Shifted ξ μ) {A : Pf.Virtual G} (hA : Pf.Series G (P.induce.obj W) A) :
    ∃ T : Pf.SimpleObject G, G.Occurs T.val μ ∧
      T.val.IsSubquotient (P.induce.obj Z) ∧ T.val.IsSubquotient (P.induce.obj W) :=
  hA.in_both (P.subquotient hz fun _ hu ↦ External.weaklyGoodVanishing ht (hw.subquotient hu))
    (hs.occurs hi ho)

end Upq.Aq
end
