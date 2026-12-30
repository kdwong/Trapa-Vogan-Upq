import SharedGK.Modules.Basic
import SharedGK.ParabolicPairs.CompactLevi
import SharedGK.CompactFunctors.CoefficientRestriction
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Compact restriction and the derived Zuckerman functors. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  (Q : ProperThetaStableParabolic P B)
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (hb : IsLinearlyReductive.{0} B)

open Representations
local notation "r" => compactMap Q ha hb

/-- Compatibility of compact restriction with the pullback of the group action. -/
def restrictionIdentity :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    restrictCompactFunctor Q.compactPairRestriction ≅ (r).restrict := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  exact coefficientRestriction (ambientPresentation P ha) (restrictedPresentation Q hb)
    Q.compactPairRestriction r (fun _ ↦ rfl)

/-- Isomorphism of the two right adjoints of compact restriction. -/
def zuckermanIso :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    zuckermanFunctor.{0, 0} (Q := Q.ambientPair) P.preservesBracket
      Q.restriction.toCoalgHom.toLinearMap ≅ (r).zuckerman := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  exact coefficientZuckerman (ambientPresentation P ha) (restrictedPresentation Q hb)
    Q.compactPairRestriction r (fun _ ↦ rfl) P.preservesBracket

/-- An isomorphism of functors gives isomorphisms of the derived functors.
The identity functors allow the same comparison on restricted resolutions. -/
def deriveRightIso {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughInjectives C] {F G : C ⥤ D}
    [F.Additive] [G.Additive] (e : F ≅ G) (n : ℕ) : F.rightDerived n ≅ G.rightDerived n :=
  RightDerived.projectionIso F (𝟭 D) (𝟭 C) (F' := G) e n

/-- The right adjoints agree in every degree. -/
def zuckermanIdentity (n : ℕ) :
    letI := ambientPresentation P ha
    letI := restrictedPresentation Q hb
    zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap n ≅ (r).rightZuckerman n := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  let G : Representations.{0} Q.ambientPair ⥤ Representations.{0} P.pairCoordinates :=
    (r).zuckerman
  let _ : G.Additive := (r).zuckerman_additive
  exact deriveRightIso (G := G) (zuckermanIso Q ha hb) n

end ClassicalFPP.ABPTV
