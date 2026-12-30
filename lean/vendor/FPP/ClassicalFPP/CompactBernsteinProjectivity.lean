import ClassicalFPP.LieRestrictionProjectivity
import ClassicalFPP.CartanCompactLiePairs

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "𝔪" => Q.ambientPair.inclusion.range

private def ambientTangentSubcomodule (hB : AlgebraicPointsSeparate B) :
    letI := Q.ambientPair.adjoint
    TauCeti.Subcomodule ℂ B 𝔤 :=
  subcomoduleOfAlgebraicPoints hB Q.ambientPair.adjoint (𝔪).toSubmodule (by
    intro p x hx
    obtain ⟨D, rfl⟩ := hx
    refine ⟨conjugateTangent (toConv p) D, ?_⟩
    exact (Q.ambientPair.inclusion_conjugateTangent Q.ambient_preservesBracket
      Q.ambient_adjoint_differential (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤)) (toConv p) D).symm)

private def ambientTangentPair (hB : AlgebraicPointsSeparate B) : GKCoordinates B (𝔪) where
  inclusion := Q.ambientPair.inclusion.rangeRestrict
  adjoint :=
    let _ := Q.ambientPair.adjoint
    TauCeti.Subcomodule.instComodule (Q.ambientTangentSubcomodule hB)

private instance ambientTangentPresentation (hB : AlgebraicPointsSeparate B) :
    (Q.ambientTangentPair hB).Presentation :=
  (inferInstance : Q.ambientPair.Presentation).subalgebra _ (LieHom.ext fun _ ↦ rfl) (by
    let _ := Q.ambientPair.adjoint
    exact (TauCeti.Subcomodule.subtype (Q.ambientTangentSubcomodule hB)).map_coact)

/-- Restricting from the ambient Lie algebra to its compact Lie algebra at the
compact Levi group preserves projective objects. -/
theorem restrictLeviToCompactLie_preservesProjectiveObjects
    (hC : AlgebraicPointsSeparate Coord) (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    (Representations.restrictLieFunctor P.k.incl
      (Q.compactLieAtLeviGroup_inclusion hC)
      (Q.compactLieAtLeviGroup_adjoint hC)).PreservesProjectiveObjects := by
  let _ := Q.ambientPair.adjoint
  exact RationalCoinduction.restrictLie_preservesProjectiveObjects P.k Q.ambientPair
    (Q.compactLieAtLeviGroup hC) Q.ambient_preservesBracket
    (Q.compactLieAtLeviGroup_adjoint hC) (Q.compactLieAtLeviGroup_inclusion hC)
    Q.ambient_adjoint_differential (𝔪) (Q.ambientTangentPair hB)
    (TauCeti.Subcomodule.subtype (Q.ambientTangentSubcomodule hB)).map_coact
    (LieHom.ext fun _ ↦ rfl) Q.ambientPair.inclusion.surjective_rangeRestrict hB l hl h₁

/-- Lie coinduction at the compact group of an ambient pair is exact on
epimorphisms when the common compact group admits normalized averaging. -/
theorem ambientLieCoinduction_preservesEpimorphisms
    (H : LieSubalgebra ℂ 𝔤) (Hpair : GKCoordinates B H) [Hpair.Presentation]
    (hi : (H.incl.toLinearMap.rTensor B).comp Hpair.adjoint.coact =
      Q.ambientPair.adjoint.coact.comp H.incl.toLinearMap)
    (hinc : H.incl.comp Hpair.inclusion = Q.ambientPair.inclusion)
    (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    (RationalCoinduction.lieCoinductionFunctor H Q.ambientPair Hpair
      Q.ambient_preservesBracket hi hinc).PreservesEpimorphisms := by
  let _ := Q.ambientPair.adjoint
  exact RationalCoinduction.lieCoinduction_preservesEpimorphisms H Q.ambientPair Hpair
    Q.ambient_preservesBracket hi hinc
    Q.ambient_adjoint_differential (𝔪) (Q.ambientTangentPair hB)
    (TauCeti.Subcomodule.subtype (Q.ambientTangentSubcomodule hB)).map_coact
    (LieHom.ext fun _ ↦ rfl) Q.ambientPair.inclusion.surjective_rangeRestrict hB l hl h₁

/-- Rational coinduction from the actual parabolic preserves epimorphisms
under normalized averaging for the common compact Levi. -/
theorem parabolicLieCoinduction_preservesEpimorphisms
    (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    (RationalCoinduction.lieCoinductionFunctor Q.q Q.ambientPair Q.parabolicPair
      Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion).PreservesEpimorphisms :=
  Q.ambientLieCoinduction_preservesEpimorphisms Q.q Q.parabolicPair Q.parabolic_adjoint
    Q.parabolic_inclusion hB l hl h₁

end ClassicalFPP.ProperThetaStableParabolic
