import Upq.Aq.NormalizedStages
import ClassicalFPP.LieInductionCompactBaseChange

/-! # Restriction of the intermediate derived functor to the Levi subalgebra -/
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

abbrev cut (Q : Parabolic H B) (k : Fin B.length) :=
  restrictLieFunctor _ (stable Q k).inclusion.1 (stable Q k).inclusion.2

abbrev cutFine := restrictLieFunctor _ h.sub_inclusion.1 h.sub_inclusion.2

abbrev gamma (n : ℕ) :=
  zuckermanDerived Q.N.parabolicPresentation.preservesBracket h.outerPresentation.preservesBracket
    h.onOuter.coordinate.toCoalgHom.toLinearMap n

abbrev gammaSub (n : ℕ) :=
  zuckermanDerived (stable Q k).presentation.preservesBracket h.finePresentation.preservesBracket
    h.onSub.coordinate.toCoalgHom.toLinearMap n

abbrev gammaInner (R : Parabolic G I) (n : ℕ) :=
  zuckermanDerived G.algebraic.preservesBracket R.N.ambient_bracket
    R.N.compact.coordinate.toCoalgHom.toLinearMap n

def restrictIso (n : ℕ) : h.gamma n ⋙ cut Q k ≅ h.cutFine ⋙ h.gammaSub n :=
  RationalInduction.zuckermanDerivedLieRestrictionIso _ h.onOuter h.onSub rfl
    P.N.ambientPresentation.separates Q.N.parabolicPresentation.preservesBracket
    h.outerPresentation.preservesBracket (stable Q k).inclusion.2 h.sub_inclusion.2
    (stable Q k).inclusion.1 h.sub_inclusion.1 Q.N.parabolicPresentation.adjoint_differential
    h.outerPresentation.adjoint_differential (stable Q k).presentation.preservesBracket
    h.finePresentation.preservesBracket n

def twistIso (n : ℕ) :
    h.gammaSub n ⋙ characterTwistFunctor (normalized Q k) ≅
      characterTwistFunctor h.middleTwist ⋙ h.gammaSub n :=
  zuckermanDerivedCharacterTwistIso h.onSub (stable Q k).presentation.preservesBracket
    (normalized Q k) h.middleTwist ⟨rfl,fun _ ↦ rfl⟩ h.finePresentation.preservesBracket n

def inflateIso (n : ℕ) :
    gammaInner R n ⋙ (u.large G).inflate ≅ h.small.inflate ⋙ h.gammaSub n :=
  (u.large G).derived h.small R.N.compact h.onSub G.algebraic.preservesBracket
    (stable Q k).presentation.preservesBracket rfl R.N.ambient_bracket
    h.finePresentation.preservesBracket P.realized.reductive n

def cutIso (Y : Representations.{0} R.N.ambientPair) :
    h.cutFine.obj (h.intermediate Y) ≅ pairCharacterTwist h.middleTwist (h.small.inflate.obj Y) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ Y.V)
    ((show ConnectedPair h.fine from P.realized.connected).intertwines _ ?_)
  intro x v
  rfl

def derivedIso (n : ℕ) (Y : Representations.{0} R.N.ambientPair) :
    (cut Q k).obj ((h.gamma n).obj (h.intermediate Y)) ≅
      pairCharacterTwist (normalized Q k) ((u.large G).inflate.obj ((gammaInner R n).obj Y)) :=
  (h.restrictIso n).app _ ≪≫ (h.gammaSub n).mapIso (h.cutIso Y) ≪≫
    (h.twistIso n).symm.app _ ≪≫
    (characterTwistFunctor (normalized Q k)).mapIso ((h.inflateIso n).symm.app Y)

end Compatible
end Upq.Aq.Nest
end
