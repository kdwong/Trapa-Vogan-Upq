import AlgebraicFPP.Symplectic.RotationEigenPoint
import ClassicalFPP.SectionFourOriginalPairConjugation
import ClassicalFPP.SectionFourOriginalUnitaryRealForm
import ClassicalFPP.HermitianInertia

noncomputable section
open Matrix Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate ComplexOrder

set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

section CompactForm
variable (r : ℕ) (c : Fin r → ℝ)
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r
local notation "N" => Matrix Idx Idx ℂ
local notation "γB" => CoordinateConjugation.complexification L
local notation "T" => compactLeviComplexDefiningMatrix r c

local instance : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
local instance : Module.Flat ℂ B := Module.Flat.of_free

private theorem defining_conjugate_transpose (p : WithConv (B →ₐ[ℂ] ℂ)) :
    ((T).map ((γB).point p).ofConv).conjTranspose = ((T).map p.ofConv).transpose := by
  ext i j
  change conj (conj (p.ofConv ((γB).equiv
      ((1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix r c j i)))) =
    p.ofConv ((1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix r c j i)
  rw [CoordinateConjugation.complexification_tmul, map_one, Complex.conj_conj]

private theorem defining_orthogonal (f : B →ₐ[ℂ] ℂ) :
    ((T).map f).transpose * (T).map f = 1 := by
  let ζ : L →ₐ[ℝ] ℂ := (f.restrictScalars ℝ).comp Algebra.TensorProduct.includeRight
  have h := congrArg (fun Z : Matrix Idx Idx L ↦ Z.map ζ)
    (compactLeviGenericMatrix_orthogonal r c)
  change ((compactLeviGenericMatrix r c).map ζ).transpose *
    (compactLeviGenericMatrix r c).map ζ = 1
  simpa only [Matrix.map_mul, Matrix.transpose_map,
    Matrix.map_one _ (map_zero ζ) (map_one ζ)] using h

/-- The original compact action preserves the positive Euclidean form
at conjugate pairs of all complex algebraic points. -/
theorem originalCompactLeviDefining_compact_form (p : WithConv (B →ₐ[ℂ] ℂ))
    (v w : Idx → ℂ) :
    matrixSesquilinear (1 : N)
      (atPoint ((γB).point p).ofConv (originalCompactLeviDefiningGKModule r c).coaction v)
      (atPoint p.ofConv (originalCompactLeviDefiningGKModule r c).coaction w) =
        matrixSesquilinear (1 : N) v w := by
  have hp (f : B →ₐ[ℂ] ℂ) (v : Idx → ℂ) :
      atPoint f (originalCompactLeviDefiningGKModule r c).coaction v = (T).map f *ᵥ v := by
    rw [originalCompactLeviPoint_defining_action, ← originalCompactLeviPoint_defining_matrix]
  rw [hp, hp, matrixSesquilinear_apply, matrixSesquilinear_apply,
    Matrix.one_mulVec, Matrix.one_mulVec, Matrix.star_mulVec, defining_conjugate_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, defining_orthogonal, Matrix.one_mulVec]

end CompactForm

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "c" => compactFactorSignedLevel p q a
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "hB" => compactFactorAlgebraicPointsSeparate p q a ha
local notation "E" => originalPositiveFactorDefiningModule p q a ha
local notation "S" => originalRotationEigenspace (p + q) c hB ((a : ℂ) * Complex.I)
local notation "γ" => originalRotationLeviPairConjugation (p + q) c hB
local notation "N" => Matrix (Fin (p + q) ⊕ Fin (p + q)) (Fin (p + q) ⊕ Fin (p + q)) ℂ

def originalPositiveFactorCompactForm : (E).V →ₗ⋆[ℂ] (E).V →ₗ[ℂ] ℂ := by
  letI := (originalRotationLeviDefiningModule (p + q) c hB).coaction
  exact (matrixSesquilinear (1 : N)).domRestrict₁₂ (S).carrier.toSubmodule (S).carrier.toSubmodule

theorem originalPositiveFactorCompactForm_separating :
    (originalPositiveFactorCompactForm p q a ha).SeparatingLeft := by
  intro v hv
  apply Subtype.ext
  have hz := hv v
  change matrixSesquilinear (1 : N) v.val v.val = 0 at hz
  rw [matrixSesquilinear_apply, Matrix.one_mulVec] at hz
  exact dotProduct_star_self_eq_zero.mp hz

theorem originalPositiveFactorCompactForm_invariant
    (f : WithConv (B →ₐ[ℂ] ℂ)) (v w : (E).V) :
    originalPositiveFactorCompactForm p q a ha
      (atPoint ((γ).coordinate.point f).ofConv (E).coaction v)
      (atPoint f.ofConv (E).coaction w) = originalPositiveFactorCompactForm p q a ha v w := by
  have hn := originalRotationEigenspace_point (p + q) c hB ((a : ℂ) * Complex.I)
  exact (congrArg₂ (fun x y ↦ matrixSesquilinear (1 : N) x y)
    (hn ((γ).coordinate.point f).ofConv v).symm (hn f.ofConv w).symm).trans
      (originalCompactLeviDefining_compact_form (p + q) c f v.val w.val)

theorem originalPositiveFactorDeterminant_compact_unitary (n : ℕ)
    (f : WithConv (B →ₐ[ℂ] ℂ)) :
    conj (((γ).coordinate.point f).ofConv
        ((originalPositiveFactorDeterminantCharacter p q a ha n).value : B)) *
      f.ofConv ((originalPositiveFactorDeterminantCharacter p q a ha n).value : B) = 1 := by
  have h := det_atPoint_conjugate_mul (E).coaction (γ).coordinate
    (originalPositiveFactorCompactForm p q a ha)
    (originalPositiveFactorCompactForm_separating p q a ha)
    (originalPositiveFactorCompactForm_invariant p q a ha) f
  rw [det_atPoint, det_atPoint] at h
  change conj (((γ).coordinate.point f).ofConv (pairDeterminantCoefficient E)) *
    f.ofConv (pairDeterminantCoefficient E) = 1 at h
  change conj (((γ).coordinate.point f).ofConv (pairDeterminantCoefficient E ^ (n + 1))) *
    f.ofConv (pairDeterminantCoefficient E ^ (n + 1)) = 1
  rw [map_pow, map_pow, map_pow, ← mul_pow, h, one_pow]

/-- The common determinant power is unitary for the ORIGINAL real
conjugation of the actual positive eigenspace Levi pair. -/
theorem originalPositiveFactorDeterminant_unitary (n : ℕ) :
    (originalPositiveFactorDeterminantCharacter p q a ha n).IsUnitary γ := by
  constructor
  · intro Y
    have ht : (originalPositiveFactorLieEquiv p q a ha
        (originalRotationLeviConjugation (p + q) c Y)).trace =
          -conj ((originalPositiveFactorLieEquiv p q a ha Y).trace) := by
      rw [originalPositiveFactorLieEquiv_conjugation, Matrix.neg_mul, Matrix.neg_mul,
        Matrix.trace_neg, Matrix.trace_mul_cycle,
        signedSymplecticSignMatrix_square (compactFactorSigns p q) (compactFactorSigns_square p q),
        Matrix.one_mul, Matrix.trace_conjTranspose]
      rfl
    change (originalPositiveFactorDeterminantCharacter p q a ha n).differential
      (originalRotationLeviConjugation (p + q) c Y) = _
    rw [originalPositiveFactorDeterminant_differential, ht,
      originalPositiveFactorDeterminant_differential, map_mul, map_natCast, mul_neg]
  · exact originalPositiveFactorDeterminant_compact_unitary p q a ha n

end ClassicalFPP.SectionFour
