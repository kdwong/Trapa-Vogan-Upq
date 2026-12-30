import AlgebraicFPP.HCForms
import ClassicalFPP.RealInfinitesimalCharacter

/-! The real infinitesimal character criterion for Hermiticity, in the
algebraic category of Harish–Chandra modules. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false

namespace ClassicalFPP.ABPTV

universe u v w
variable {A₀ : Type u} {g₀ : Type v} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]

/-- An isomorphism with the Cartan twist commutes with the compact
action and intertwines the Lie algebra action with its twist by θ. -/
def IsIsomorphicToCartanTwist {P : CartanPair A₀ g₀}
    (R : P.pairCoordinates.Presentation) (X : HC.{w} R.pair) : Prop :=
  ∃ T : X.obj.V ≃ₗ[ℂ] X.obj.V,
    (inCoordinates (P := P.pairCoordinates) R X).coaction.coact.comp T.toLinearMap =
      (T.toLinearMap.rTensor (ℂ ⊗[ℝ] A₀)).comp
        (inCoordinates (P := P.pairCoordinates) R X).coaction.coact ∧
    ∀ (Y : g₀) (v : X.obj.V),
      T (X.obj.lieAction (1 ⊗ₜ[ℝ] Y) v) =
        X.obj.lieAction (1 ⊗ₜ[ℝ] P.theta Y) (T v)

/-- Theorem 2.4 of the paper, stated as an external hypothesis.
See Davis–Mason-Brown, Lemma 2.4, arXiv:2411.01372. -/
def HermitianCriterionStatement (P : CartanPair A₀ g₀)
    [R : P.pairCoordinates.Presentation] : Prop :=
  ∀ (X : HC.{w} R.pair) (C : PositiveCartan (ℂ ⊗[ℝ] g₀)),
    Simple X → C.HasRealInfinitesimalCharacter X.obj.lieAction →
      (IsIsomorphicToCartanTwist (P := P) R X ↔ IsHermitian (P := P) R X)

end ClassicalFPP.ABPTV
