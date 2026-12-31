import Upq.Aq.OuterDegree

/-! # The intermediate cohomology on the ambient Lie algebra -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Compatible
open Within Outer
variable (h : Compatible P Q R u)

abbrev gammaAmbient (n : ℕ) :=
  zuckermanDerived Q.N.ambient_bracket P.N.ambient_bracket h.ambient.coordinate.toCoalgHom.toLinearMap n

def baseChange (n : ℕ) : h.gamma n ⋙ Q.coinduceQ ≅ h.coind ⋙ h.gammaAmbient n :=
  zuckermanDerivedLieCoinductionIso Q.N.parabolic h.ambient h.onOuter rfl
    Q.N.ambient_bracket P.N.ambient_bracket Q.N.parabolicPresentation.preservesBracket
    h.outerPresentation.preservesBracket Q.N.parabolic_adjoint h.inclusion.2
    Q.N.parabolic_inclusion h.inclusion.1
    (Q.coinduce_homology _ _ ⟨Q.N.parabolic_inclusion,Q.N.parabolic_adjoint⟩)
    (P.coinduce_homology _ _ h.inclusion) n

variable {Z : Representations.{0} P.pair} {W : Representations.{0} R.pair}
  {X : Representations.{0} G.pair} {V : Representations.{0} Q.pair}

def innerDerived (hz : P.character Z) (hw : R.character W) (n : ℕ) :
    (h.gammaAmbient n).obj (P.N.normalizedCoinductionFunctor.obj Z) ≅
      Q.coinduceQ.obj ((h.gamma n).obj (h.innerCoind W)) :=
  (h.gammaAmbient n).mapIso (h.normalizedComparison hz hw) ≪≫ (h.baseChange n).symm.app _

theorem concentrated (hz : P.character Z) (hw : R.character W) (hc : Concentrated R W)
    (n : ℕ) (hn : n ≠ R.N.degree) :
    Limits.IsZero ((h.gammaAmbient n).obj (P.N.normalizedCoinductionFunctor.obj Z)) := by
  have := Q.adjunctionQ.isRightAdjoint
  exact (Q.coinduceQ.map_isZero (h.vanishes hc hn)).of_iso (h.innerDerived hz hw n)

theorem comparison (hz : P.character Z) (hw : R.character W)
    (he : X ≅ (R.N.rightInductionFunctor G.algebraic.preservesBracket R.N.degree).obj W)
    (hv : Within.Product G Q u X V) :
    Nonempty ((h.gammaAmbient R.N.degree).obj (P.N.normalizedCoinductionFunctor.obj Z) ≅
      Q.N.normalizedCoinductionFunctor.obj V) :=
  ⟨h.innerDerived hz hw _ ≪≫ Q.coinduceQ.mapIso (h.identifies he hv).some⟩

end Compatible
end Upq.Aq.Nest
end
