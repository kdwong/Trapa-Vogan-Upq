import ClassicalFPP.DeterminantTwistInfinitesimalCharacter
import ClassicalFPP.OppositePairIrreducibility
import ClassicalFPP.PairTwistIrreducibility

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{v} Q.leviPair)

private theorem normalizedLevi_hasLeviInfinitesimalCharacter
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    Q.HasLeviInfinitesimalCharacter (Q.normalizedLevi Z) (lam + (2 : ℂ) • Q.rhoU) := by
  obtain ⟨p, hp, hscalar⟩ := Q.determinantPowerLevi_hasLeviInfinitesimalCharacter Z lam 1 hχ
  have ha : (Q.determinantPowerLevi Z 1).action = (Q.normalizedLevi Z).action := by
    apply LieHom.ext
    intro x
    apply LinearMap.ext
    intro (z : Z.V)
    change characterTwistAt Z.V Z.action Q.leviRhoUCharacter (2 * (↑(1 : ℕ) : ℂ)) x z =
      Q.leviDeterminantTwist Z.action x z
    rw [characterTwistAt_apply, Q.leviDeterminantTwist_apply]
    have htrace : (2 * (↑(1 : ℕ) : ℂ)) * Q.leviRhoUCharacter x = Q.determinantTrace x := by
      change (2 * (↑(1 : ℕ) : ℂ)) * ((1 / 2 : ℂ) * Q.determinantTrace x) =
        Q.determinantTrace x
      simp only [Nat.cast_one, mul_one]
      ring
    rw [htrace]
    rfl
  rw [ha] at hscalar
  simp only [Nat.cast_one, mul_one] at hscalar
  exact ⟨p, hp, hscalar⟩

/-- Normalized opposite induction of an irreducible algebraic Levi module is
irreducible in the weakly good range. -/
theorem normalizedOppositeInduced_isIrreducible (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) :
    (Q.oppositeInducedPair (Q.normalizedLevi Z)).IsIrreducible := by
  refine Q.oppositeInducedPair_isIrreducible_of_weaklyGood (Q.normalizedLevi Z)
    ?_ lam hgood 0 le_rfl ?_
  · exact Z.isIrreducible_twistCharacter hZ _ _ _ _ _ _
  · simpa only [Complex.ofReal_zero, zero_add] using
      Q.normalizedLevi_hasLeviInfinitesimalCharacter Z lam hχ

/-- The same irreducibility holds for all nonnegative integral determinant
twists of the original inducing coefficient, followed by normalization. -/
theorem determinantPowerOppositeInduced_isIrreducible (hZ : Z.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hgood : InWeaklyGoodRange (Q.shiftedPairing lam))
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam) (n : ℕ) :
    (Q.oppositeInducedPair (Q.determinantPowerLevi Z (n + 1))).IsIrreducible := by
  refine Q.oppositeInducedPair_isIrreducible_of_weaklyGood (Q.determinantPowerLevi Z (n + 1))
    ?_ lam hgood (2 * (n : ℝ)) (by positivity) ?_
  · exact Z.isIrreducible_twistCharacter hZ _ _ _ _ _ _
  · have hshift : (2 * (↑(n + 1) : ℂ)) = ((2 * (n : ℝ) : ℝ) : ℂ) + 2 := by
      push_cast
      ring
    rw [← hshift]
    exact Q.determinantPowerLevi_hasLeviInfinitesimalCharacter Z lam _ hχ

end ClassicalFPP.ProperThetaStableParabolic
