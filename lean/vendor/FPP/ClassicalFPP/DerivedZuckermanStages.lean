import ClassicalFPP.CommutingRestrictions
import ClassicalFPP.InjectiveDerivedFunctor
import ClassicalFPP.SectionFourZuckermanStages
import ClassicalFPP.LieRestrictionCoinduction

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

instance lieCoinductionFunctor_additive {A g : Type u}
    [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (H : LieSubalgebra ℂ g) (P : GKCoordinates A g) [P.Presentation] (P₀ : GKCoordinates A H) [P₀.Presentation]
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hp : (H.incl.toLinearMap.rTensor A).comp P₀.adjoint.coact =
      P.adjoint.coact.comp H.incl.toLinearMap)
    (ip : H.incl.comp P₀.inclusion = P.inclusion) :
    (RationalCoinduction.lieCoinductionFunctor H P P₀ hP hp ip).Additive :=
  (RationalCoinduction.lieCoinductionAdjunction H P P₀ hP hp ip).right_adjoint_additive

section LieCoinduction

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] (H : LieSubalgebra ℂ g)
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates A H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint)
  (hp : (H.incl.toLinearMap.rTensor A).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)

local notation "L₁" => restrictLieFunctor H.incl ip hp
local notation "L₂" => restrictLieFunctor H.incl iq hq
local notation "C₁" => RationalCoinduction.lieCoinductionFunctor H P P₀ hP hp ip
local notation "C₂" => RationalCoinduction.lieCoinductionFunctor H Q Q₀ hQ hq iq
local notation "Γ₁" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "Γ₀" => zuckermanFunctor (Q := Q₀) hP₀ s.coordinate.toCoalgHom.toLinearMap

/-- Compact restriction and Lie restriction commute when both compact
group maps have the same coordinate homomorphism. -/
def restrictLieCompactIso : (L₁) ⋙ restrictCompactFunctor s ≅ restrictCompactFunctor r ⋙ (L₂) := by
  exact NatIso.ofComponents (RationalInduction.restrictCompactLieIsoApp H r s hrs hp hq ip iq)
    (by intro X Y f; exact hom_ext rfl)

/-- Rational coinduction at a fixed compact group can be moved through
derived Zuckerman induction when both Lie coinductions are exact. -/
def zuckermanDerivedLieCoinductionIso
    (h₁ : (C₁).PreservesHomology) (h₂ : (C₂).PreservesHomology) (n : ℕ) :
    zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap n ⋙ (C₁) ≅
      (C₂) ⋙ zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n := by
  letI := enoughInjectives hQ
  letI := enoughInjectives hQ₀
  let a := restrictCompactZuckermanAdjunction r hP
  let a₀ := restrictCompactZuckermanAdjunction s hP₀
  let b := RationalCoinduction.lieCoinductionAdjunction H P P₀ hP hp ip
  let b₀ := RationalCoinduction.lieCoinductionAdjunction H Q Q₀ hQ hq iq
  letI : (Γ₁).Additive := a.right_adjoint_additive
  letI : (Γ₀).Additive := a₀.right_adjoint_additive
  letI : (C₁).PreservesHomology := h₁
  letI : (C₂).PreservesHomology := h₂
  letI : (L₂).PreservesMonomorphisms := by
    constructor
    intro X Y f hf
    letI := hf
    exact mono_of_injective _ (injective_of_mono f)
  exact RightDerived.projectionIsoOfLeftAdjoints a a₀ b b₀
    (restrictLieCompactIso H r s hrs hp hq ip iq) n

end LieCoinduction

end ClassicalFPP.Representations
