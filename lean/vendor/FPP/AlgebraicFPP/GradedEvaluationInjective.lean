import AlgebraicFPP.ParabolicNegativeGrading
import ClassicalFPP.GradedCoinductionMultiplicity

/-! Evaluation on the initial eigenspace in algebraic coinduction. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace InductionStage.NegativeGrading
open RationalComodule Representations RationalCoinduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {I : InductionStage P B}
  (a : I.NegativeGrading) (U : Representations.{0} I.parabolicPair)
  (s : ℂ) (hs : ∀ v, U.action a.grading v = s • v)
local notation "Y" => I.coinduction.obj U
local notation "ε" => inducingEvaluation I.parabolic U I.ambientPresentation.preservesBracket

include hs in
theorem vanishing_below {t : ℂ} (ht : t.re < s.re) {v : (Y).V}
    (hv : (Y).action (I.ambientPair.inclusion a.tangent) v = t • v) : v = 0 := by
  letI := R.pair.finite
  rw [a.compact] at hv
  by_contra hn
  exact ht.not_ge (coinduced_eigenvalue_re_ge I.parabolic U
    I.ambientPresentation.preservesBracket a.disjoint a.basis a.weight a.grading a.eigen
    a.negative s hs t v hn hv)

include hs in
/-- At the initial eigenvalue only the empty monomial can have
nonzero evaluation. Thus ordinary evaluation is injective on the
initial eigenspace. -/
theorem evaluation_detects {v : (Y).V}
    (hv : (Y).action (I.ambientPair.inclusion a.tangent) v = s • v)
    (he : (ε) v = 0) : v = 0 := by
  letI := R.pair.finite
  rw [a.compact] at hv
  by_contra hn
  obtain ⟨w,hw,hw'⟩ := coinduced_jointEigenvalue_eq_word I.parabolic U
    I.ambientPresentation.preservesBracket a.disjoint a.basis (fun _ : Unit ↦ a.grading)
    (fun _ ↦ a.weight) (fun _ ↦ a.eigen) (fun _ ↦ s) (fun _ ↦ hs)
    (fun _ ↦ s) v hn (fun _ ↦ hv)
  have h₀ (l : List a.index) : ((l.map a.weight).sum).re ≤ 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,Complex.add_re]
      exact add_nonpos (a.negative i).le ih
  have hw₀ : w = [] := by
    have e : s = s - (w.map a.weight).sum := hw' ()
    cases w with
    | nil => rfl
    | cons i l =>
      have er := congrArg Complex.re e
      rw [Complex.sub_re,List.map_cons,List.sum_cons,Complex.add_re] at er
      linarith [a.negative i,h₀ l]
  have hunit : envelopingAntipode (1 : UniversalEnvelopingAlgebra ℂ g) = 1 := by
    simpa only [map_one] using (envelopingAntipode_algebraMap (g := g) 1)
  rw [hw₀,pbwMonomial_nil,hunit] at hw
  exact hw ((inducingEvaluation_eq_toEnveloping_one I.parabolic U
    I.ambientPresentation.preservesBracket v).symm.trans he)

end InductionStage.NegativeGrading

end ClassicalFPP
