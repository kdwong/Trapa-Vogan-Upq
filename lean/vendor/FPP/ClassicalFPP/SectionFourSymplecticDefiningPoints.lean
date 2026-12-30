import ClassicalFPP.SectionFourSymplecticCompactGroup
import ClassicalFPP.SectionFourSymplecticNeighbors

/-! The original rational noncompact summands from the defining compact
matrix representation, with the Cartan coordinates constructed. -/

noncomputable section
open LieAlgebra WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {I : Type*} [Fintype I] [LinearOrder I]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "spC" => LieAlgebra.Symplectic.sp I ℂ
local notation "KC" => symplecticComplexCompact (I := I)

/-- The compact point coordinates follow from the defining symplectic
orthogonal matrices and the original adjoint representation. The target
noncompact decomposition and its two actions are conclusions. -/
def symplecticCartanCoordinatesOfDefiningPoints (P : CartanPair A₀ g₀)
    (c : 𝔤 ≃ₗ⁅ℂ⁆ spC)
    (hθ : ∀ X : 𝔤, (c (complexificationLieEquiv P.theta X)).val = -(c X).val.transpose)
    (a : WithConv (A →ₐ[ℂ] ℂ) →* KC)
    (hAd : ∀ k X, (c (atPoint k.ofConv P.adjoint X)).val =
      (a k).val.val * (c X).val * ((a k)⁻¹).val.val) :
    SymplecticCartanMatrixCoordinates P I where
  lie := symplecticCartanLieCoordinates c
  noncompact_iff := symplecticCartanLieCoordinates_noncompact c hθ
  points := symplecticComplexCompactEquiv.toMonoidHom.comp a
  adjoint k X := by
    change (symplecticCartanLieCoordinates c (atPoint k.ofConv P.adjoint X)).val =
      symplecticLeviGroupMatrix (symplecticComplexCompactEquiv (a k)) *
        (symplecticCartanLieCoordinates c X).val *
          symplecticLeviGroupMatrix (symplecticComplexCompactEquiv (a k))⁻¹
    rw [symplecticCartanLieCoordinates_apply, symplecticCartanLieCoordinates_apply,
      symplecticCayley_apply, hAd]
    exact symplecticComplexCompact_adjoint (a k) (c X)

section Concrete

local notation "spR" => LieAlgebra.Symplectic.sp I ℝ

variable [IsSemisimple ℝ (LieAlgebra.Symplectic.sp I ℝ)]

/-- The scalar extension and compact point coordinates are constructed for
the concrete real symplectic Lie algebra with its prescribed involution. -/
def concreteSymplecticCartanCoordinatesOfDefiningPoints
    (P : CartanPair A₀ spR) (hθ : ∀ X, (P.theta X).val = -X.val.transpose)
    (a : WithConv (A →ₐ[ℂ] ℂ) →* KC)
    (hAd : ∀ k X,
      (symplecticComplexification (atPoint k.ofConv P.adjoint X)).val =
        (a k).val.val * (symplecticComplexification X).val * ((a k)⁻¹).val.val) :
    SymplecticCartanMatrixCoordinates P I :=
  symplecticCartanCoordinatesOfDefiningPoints P symplecticComplexification
    (symplecticComplexification_theta P.theta hθ) a hAd

/-- Both rational symmetric summands embed in the ORIGINAL noncompact
representation. Neither the target block coordinates nor their actions
are assumed. The original defining-point and adjoint identifications
remain explicit hypotheses. -/
theorem exists_concreteSymplecticNoncompactCoactions
    (P : CartanPair A₀ spR) (hθ : ∀ X, (P.theta X).val = -X.val.transpose)
    (a : WithConv (A →ₐ[ℂ] ℂ) →* KC)
    (hAd : ∀ k X,
      (symplecticComplexification (atPoint k.ofConv P.adjoint X)).val =
        (a k).val.val * (symplecticComplexification X).val * ((a k)⁻¹).val.val)
    (D : CompactWeightData P) (hA : AlgebraicPointsSeparate A) :
    let C := concreteSymplecticCartanCoordinatesOfDefiningPoints P hθ a hAd
    ∃ dplus dminus : RationalRepresentation A₀ (symmetricMatrices I),
      (letI := P.adjoint; letI := dplus; letI := D.noncompact.instComodule
       ∃ F : Hom ℂ A (symmetricMatrices I) D.noncompact,
        F.toLinearMap = symplecticNativeUpper C D ∧ Function.Injective F.toLinearMap ∧
          ∀ k B, atPoint k.ofConv dplus B =
            symmetricCongruence (symplecticComplexCompactEquiv (a k)).val B) ∧
      (letI := P.adjoint; letI := dminus; letI := D.noncompact.instComodule
       ∃ F : Hom ℂ A (symmetricMatrices I) D.noncompact,
        F.toLinearMap = symplecticNativeLower C D ∧ Function.Injective F.toLinearMap ∧
          ∀ k B, atPoint k.ofConv dminus B =
            dualSymmetricCongruence (symplecticComplexCompactEquiv (a k)) B) := by
  intro C
  obtain ⟨dplus, ⟨Fplus, hFplus⟩, hp⟩ := exists_symplecticNativeUpperCoaction C D hA
  obtain ⟨dminus, ⟨Fminus, hFminus⟩, hm⟩ := exists_symplecticNativeLowerCoaction C D hA
  refine ⟨dplus, dminus, ?_, ?_⟩
  · refine ⟨Fplus, hFplus, ?_, hp⟩
    rw [hFplus]
    exact symplecticNativeUpper_injective C D
  · refine ⟨Fminus, hFminus, ?_, hm⟩
    rw [hFminus]
    exact symplecticNativeLower_injective C D

end Concrete
end ClassicalFPP.SectionFour
