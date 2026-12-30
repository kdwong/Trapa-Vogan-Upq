import ClassicalFPP.SectionFourOriginalRealConjugation
import ClassicalFPP.CompactLieHermitianConjugation

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] K
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "κ" => realLieConjugation spR
local notation "γA" => CoordinateConjugation.complexification K

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp
local instance : IsKilling ℂ g := isKilling_complexification
local instance : Module.Free ℂ A := Module.Free.of_divisionRing ℂ A
local instance : Module.Flat ℂ A := Module.Flat.of_free

theorem compactSymplecticDefiningPoints_conjugation (p : WithConv (A →ₐ[ℂ] ℂ)) :
    (compactSymplecticDefiningPoints r ((γA).point p)).val.val =
      (compactSymplecticDefiningPoints r p).val.val.map (starRingEnd ℂ) := by
  rw [compactSymplecticDefiningPoints_matrix, compactSymplecticDefiningPoints_matrix]
  ext i j
  change conj (p.ofConv ((γA).equiv ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j))) =
    conj (p.ofConv ((1 : ℂ) ⊗ₜ[ℝ] compactSymplecticGenericMatrix r i j))
  rw [CoordinateConjugation.complexification_tmul, map_one]

theorem compactOriginalAdjoint_conjugation (p : WithConv (A →ₐ[ℂ] ℂ)) (Y : g) :
    κ (atPoint p.ofConv (compactOriginalAdjoint r) Y) =
      atPoint ((γA).point p).ofConv (compactOriginalAdjoint r) (κ Y) := by
  apply (symplecticComplexification (I := Fin r)).injective
  apply Subtype.ext
  change (symplecticComplexification
    (complexificationConjugation spR (atPoint p.ofConv (compactOriginalAdjoint r) Y))).val =
    (symplecticComplexification (atPoint ((γA).point p).ofConv (compactOriginalAdjoint r)
      (complexificationConjugation spR Y))).val
  rw [symplecticComplexification_conjugation, compactOriginalAdjoint_atPoint,
    compactOriginalAdjoint_atPoint]
  change ((compactSymplecticDefiningPoints r p).val.val * (symplecticComplexification Y).val *
      (compactSymplecticDefiningPoints r p⁻¹).val.val).map (starRingEnd ℂ) =
    (compactSymplecticDefiningPoints r ((γA).point p)).val.val *
      (symplecticComplexification (complexificationConjugation spR Y)).val *
        (compactSymplecticDefiningPoints r (((γA).point p)⁻¹)).val.val
  rw [Matrix.map_mul, Matrix.map_mul, symplecticComplexification_conjugation,
    compactSymplecticDefiningPoints_conjugation, ← (γA).point_inv,
    compactSymplecticDefiningPoints_conjugation]

/-- The constructed original symplectic Cartan pair is defined over its
original real Lie algebra and real compact coordinate algebra. -/
theorem originalSymplecticCartanPair_real :
    (originalSymplecticCartanPair r).AdjointDefinedOverReal := by
  intro Y
  apply tensor_eq_of_algebraicPoints (compactCoordinateAlgebraicPointsSeparate r)
  intro f
  rw [CoordinateConjugation.tensorComponent_congr, CoordinateConjugation.functional_point]
  change atPoint f (compactOriginalAdjoint r) (κ Y) =
    κ (atPoint ((γA).point (toConv f)).ofConv (compactOriginalAdjoint r) Y)
  have h := compactOriginalAdjoint_conjugation r ((γA).point (toConv f)) Y
  rw [(γA).point_involutive] at h
  exact h.symm

def originalSymplecticPairConjugation :
    PairConjugation (originalSymplecticCartanPair r).pairCoordinates :=
  (originalSymplecticCartanPair r).pairCoordinatesConjugation (originalSymplecticCartanPair_real r)

end ClassicalFPP.SectionFour
