import ClassicalFPP.RationalCoinduction
import ClassicalFPP.RationalAdjunctionEmbedding
import ClassicalFPP.ParabolicCoinductionInfinitesimalCharacter

noncomputable section

open ModuleCat Langlands.RealCoveringGroups LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP.RationalCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (p : LieSubalgebra ℂ g) {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B p} [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "H" => envelopingCoinduced p Z.action
local notation "d" => EnvelopingCoinduction.action p Z.action
local notation "e" => EnvelopingCoinduction.counit p Z.action

/-- Evaluation from rational coinduction into full enveloping coinduction. -/
abbrev toEnveloping : (coinduced.{u, u, u} p Z hP).V →ₗ[ℂ] H :=
  RationalAdjunction.coefficientMap.{u, u} Z hP d e

theorem toEnveloping_injective : Function.Injective (toEnveloping p Z hP) := by
  apply RationalAdjunction.coefficientMap_injective
  intro F hF
  have hlift : ρ d = Algebra.lsmul ℂ ℂ H := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change ρ d (UniversalEnvelopingAlgebra.ι ℂ x) =
      (Algebra.lsmul ℂ ℂ H) (UniversalEnvelopingAlgebra.ι ℂ x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  apply CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U at u
  have h := hF u
  rw [hlift] at h
  change F (1 * u) = 0 at h
  change F u = 0
  exact (congrArg (fun v : U ↦ F v) (one_mul u)).symm.trans h

/-- The normalized rational submodule inherits the infinitesimal character
of the full enveloping coinduction. -/
theorem hasInfinitesimalCharacter_of_enveloping
    {χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d χ) :
    HasInfinitesimalCharacter (coinduced.{u, u, u} p Z hP).action χ :=
  hχ.of_injective (toEnveloping p Z hP) (toEnveloping_injective p Z hP)
    (RationalAdjunction.coefficientMap_enveloping.{u, u} Z hP d e)

end ClassicalFPP.RationalCoinduction

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- The actual rational normalized right inducing module has ambient
infinitesimal character shifted by the half-sum of the nilradical roots. -/
theorem normalizedCoinduced_hasInfinitesimalCharacter
    (Z : Representations.{u} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hZ : Q.HasLeviInfinitesimalCharacter Z lam) :
    HasInfinitesimalCharacter (Q.normalizedCoinduced.{u, u, u} Z).action
      (Q.C.centralCharacter (lam + Q.rhoU)) :=
  RationalCoinduction.hasInfinitesimalCharacter_of_enveloping Q.q
    (Q.normalizedParabolic Z) Q.ambient_preservesBracket
    (Q.normalizedEnvelopingCoinduced_hasInfinitesimalCharacter Z lam hZ)

end ClassicalFPP.ProperThetaStableParabolic
