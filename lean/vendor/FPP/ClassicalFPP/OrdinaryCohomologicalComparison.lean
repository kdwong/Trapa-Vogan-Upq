import ClassicalFPP.ExternalOrdinaryInduction

/-! Actual normalized induction functors in the ordinary/cohomological
comparison. The geometric hypotheses of SR--V are not replaced by
arbitrary functors. The assertion below records the precise conclusion;
no external assertion for arbitrary geometric data is introduced.
-/

noncomputable section
open CategoryTheory LieAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
universe u

variable {A₀ B C E g₀ m h a : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
  [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
  [CommRing E] [HopfAlgebra ℂ E]
  [LieRing m] [LieAlgebra ℂ m] [LieRing h] [LieAlgebra ℂ h]
  [AddCommGroup a] [Module ℂ a]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]

/-- The three actual relative parabolics and the two split-character
families occurring in the comparison. The split space is shared, so the
same continuous differential occurs on both ordinary inductions. -/
structure ComparisonData (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
    (M : GKCoordinates C m) [M.Presentation] (H : GKCoordinates E h) [H.Presentation] (a : Type u)
    [AddCommGroup a] [Module ℂ a] where
  inner : NormalizedData Q.leviPair H
  innerSplit : SplitData inner a
  cartan : RelativeNormalizedInductionData M H
  outer : NormalizedData P.pairCoordinates M
  outerSplit : SplitData outer a
  leviBracket : EnvelopingCoaction.PreservesBracket M.adjoint

namespace ComparisonData

variable {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {M : GKCoordinates C m} [M.Presentation]
  {H : GKCoordinates E h} [H.Presentation] (D : ComparisonData Q M H a)

/-- The genuine normalized inner fine principal series. -/
def innerPrincipal (γ : Representations.{u} H) (ν : Module.Dual ℂ a) : Representations.{u} Q.leviPair :=
  (D.inner.parameterFunctor (D.innerSplit.character ν) Q.levi_preservesBracket).obj γ

/-- Compact-Cartan cohomological induction of the actual character twist. -/
def discreteCoefficient (τ : PairCharacter H) (γ : Representations.{u} H) : Representations.{u} M :=
  (D.cartan.rightInductionFunctor D.leviBracket D.cartan.degree).obj (pairCharacterTwist τ γ)

/-- Ordinary induction of a specified actual Levi coefficient, with the
unchanged split differential. The full Levi may include its split center. -/
def ordinaryFrom (Z : Representations.{u} M) (ν : Module.Dual ℂ a) : Representations.{u} P.pairCoordinates :=
  (D.outer.parameterFunctor (D.outerSplit.character ν) P.preservesBracket).obj Z

/-- An actual surjective morphism from the specified induced module to
the prescribed irreducible representation. -/
def IsPrescribedQuotient (X Z : Representations.{u} P.pairCoordinates) : Prop :=
  X.IsIrreducible ∧ ∃ f : Z ⟶ X, Function.Surjective (Representations.linearMap f)

/-- The same actual X remains a quotient after identifying the actual
Levi coefficient. This requires a representation isomorphism, not just
agreement of compact weights or infinitesimal characters. -/
theorem prescribed_quotient_of_coefficient_iso
    (τ : PairCharacter H) (γ : Representations.{u} H) (ν : Module.Dual ℂ a)
    (X : Representations.{u} P.pairCoordinates)
    (hq : IsPrescribedQuotient X (D.ordinaryFrom (D.discreteCoefficient τ γ) ν))
    {Z : Representations.{u} M} (e : D.discreteCoefficient τ γ ≅ Z) :
    IsPrescribedQuotient X (D.ordinaryFrom Z ν) := by
  obtain ⟨hirr, f, hf⟩ := hq
  let eI := (D.outer.parameterFunctor (D.outerSplit.character ν) P.preservesBracket).mapIso e
  refine ⟨hirr, eI.inv ≫ f, ?_⟩
  have he : Function.Surjective (Representations.linearMap eI.inv) := by
    intro v
    refine ⟨Representations.linearMap eI.hom v, ?_⟩
    exact LinearMap.congr_fun (congrArg Representations.linearMap eI.hom_inv_id) v
  exact hf.comp he

end ComparisonData
end ClassicalFPP.OrdinaryInduction
