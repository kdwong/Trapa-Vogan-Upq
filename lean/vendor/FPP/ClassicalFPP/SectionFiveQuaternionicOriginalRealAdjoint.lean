import ClassicalFPP.SectionFiveQuaternionicProductInverseConjugation
import ClassicalFPP.SectionFiveQuaternionicAdjointCompatibility
import ClassicalFPP.ParabolicCoordinateConjugation

/-! Descent of the original quaternionic compact adjoint action to its real forms. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix LieAlgebra WithConv ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFive

private theorem signature_adjoint_conjugation
    {J : Type*} [Fintype J] [DecidableEq J]
    (H M N X : Matrix J J ℂ) (hHs : star H = H)
    (hM : H * M = M * H) (hN : H * N = N * H) :
    -H * star (M * X * N) * H =
      star N * (-H * star X * H) * star M := by
  have hMs : H * star M = star M * H := by
    have h := congrArg star hM
    simpa only [star_mul, hHs] using h.symm
  have hNs : H * star N = star N * H := by
    have h := congrArg star hN
    simpa only [star_mul, hHs] using h.symm
  rw [star_mul, star_mul]
  calc
    -H * (star N * (star X * star M)) * H =
        -(H * star N) * star X * (star M * H) := by noncomm_ring
    _ = -(star N * H) * star X * (H * star M) := by rw [hNs, hMs]
    _ = star N * (-H * star X * H) * star M := by noncomm_ring

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "K" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] K
local notation "γ" => CoordinateConjugation.complexification K
local notation "κ" => realLieConjugation g₀
local notation "e" => quaternionicSymplecticComplexification ε hε
local notation "M" => quaternionicCompactProductPoints p q
local notation "H" => (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)

attribute [local instance] LieRing.ofAssociativeRing
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ G := isKilling_complexification

/-- The original compact adjoint action respects the real involutions at
every complex algebraic point. -/
theorem quaternionicCompactOriginalAdjoint_conjugation
    (k : WithConv (B →ₐ[ℂ] ℂ)) (Y : G) :
    κ (atPoint k.ofConv (quaternionicCompactOriginalAdjoint p q) Y) =
      atPoint ((γ).point k).ofConv (quaternionicCompactOriginalAdjoint p q) (κ Y) := by
  have hγ : (M ((γ).point k)).val = star (M k⁻¹).val :=
    (quaternionicCompactProductPoints_conjugation p q k).trans (star_eq_conjTranspose _).symm
  have hγi : (M (((γ).point k)⁻¹)).val = star (M k).val := by
    rw [← (γ).point_inv]
    simpa only [inv_inv, star_eq_conjTranspose] using
      (quaternionicCompactProductPoints_conjugation p q k⁻¹)
  have hM : H * (M k).val = (M k).val * H :=
    quaternionicCompactProductPoints_commutes_signature p q k
  have hN : H * (M k⁻¹).val = (M k⁻¹).val * H :=
    quaternionicCompactProductPoints_commutes_signature p q k⁻¹
  apply (e).injective
  apply Subtype.ext
  change ((e) (complexificationConjugation g₀
      (atPoint k.ofConv (quaternionicCompactOriginalAdjoint p q) Y))).val =
    ((e) (atPoint ((γ).point k).ofConv (quaternionicCompactOriginalAdjoint p q)
      (complexificationConjugation g₀ Y))).val
  rw [quaternionicSymplecticComplexification_conjugation,
    quaternionicCompactOriginalAdjoint_atPoint,
    quaternionicCompactOriginalAdjoint_atPoint,
    quaternionicSymplecticComplexification_conjugation]
  change -H * star ((M k).val * ((e) Y).val * (M k⁻¹).val) * H =
    (M ((γ).point k)).val * (-H * star ((e) Y).val * H) *
      (M (((γ).point k)⁻¹)).val
  rw [hγ, hγi]
  exact signature_adjoint_conjugation H (M k).val (M k⁻¹).val ((e) Y).val
    (quaternionicSignatureForm_star ε) hM hN

/-- The original quaternionic symplectic Cartan pair has an adjoint coaction
defined over its real Lie algebra and real compact coordinate algebra. -/
theorem originalQuaternionicSymplecticCartanPair_real :
    (originalQuaternionicSymplecticCartanPair p q).AdjointDefinedOverReal := by
  intro Y
  apply tensor_eq_of_algebraicPoints (quaternionicCompactProductAlgebraicPointsSeparate p q)
  intro f
  rw [CoordinateConjugation.tensorComponent_congr,
    CoordinateConjugation.functional_point]
  change atPoint f (quaternionicCompactOriginalAdjoint p q) (κ Y) =
    κ (atPoint ((γ).point (toConv f)).ofConv
      (quaternionicCompactOriginalAdjoint p q) Y)
  have h := quaternionicCompactOriginalAdjoint_conjugation p q
    ((γ).point (toConv f)) Y
  rw [(γ).point_involutive] at h
  exact h.symm

end ClassicalFPP.SectionFive
