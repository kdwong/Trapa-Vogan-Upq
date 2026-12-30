import ClassicalFPP.SectionSixUnitaryGroups
import ClassicalFPP.SectionSixPairedBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinants of realified unitary matrices. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem realification_complex_basis (X : Matrix I I ℂ) :
    (complexMatrixRealification X).map (algebraMap ℝ ℂ) * compactPairBasis I =
      compactPairBasis I * Matrix.fromBlocks (X.map conj) 0 0 X := by
  change (Matrix.fromBlocks (X.map Complex.re) (-(X.map Complex.im))
    (X.map Complex.im) (X.map Complex.re)).map (algebraMap ℝ ℂ) * compactPairBasis I = _
  rw [Matrix.fromBlocks_map]
  simp only [compactPairBasis,
    Matrix.fromBlocks_multiply, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  ext (i | i) (j | j) <;>
    apply Complex.ext <;>
    simp [Matrix.fromBlocks, Matrix.map_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

theorem realification_det (X : Matrix I I ℂ) :
    (complexMatrixRealification X).det = Complex.normSq X.det := by
  have hP : (compactPairBasis I).det ≠ 0 := by
    have he := congrArg Matrix.det (compactPairBasis_mul_inverse I)
    rw [Matrix.det_mul, Matrix.det_one] at he
    exact left_ne_zero_of_mul_eq_one he
  have he := congrArg Matrix.det (realification_complex_basis X)
  have hr : ((complexMatrixRealification X).map (algebraMap ℝ ℂ)).det =
      ((complexMatrixRealification X).det : ℂ) := ((algebraMap ℝ ℂ).map_det _).symm
  have hs : (X.map conj).det = conj X.det := ((starRingEnd ℂ).map_det X).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, hr, hs] at he
  have he' : ((complexMatrixRealification X).det : ℂ) = conj X.det * X.det := by
    apply mul_right_cancel₀ hP
    simpa only [mul_comm] using he
  apply Complex.ofReal_injective
  rw [he', Complex.normSq_eq_conj_mul_self]

theorem unitary_signature_det_normSq (D : Matrix I I ℝ) (hD : D.det ≠ 0)
    (g : unitarySignatureGroup D) : Complex.normSq (g.val : Matrix I I ℂ).det = 1 := by
  have hDC : (D.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    have he : (D.map (algebraMap ℝ ℂ)).det = (D.det : ℂ) := ((algebraMap ℝ ℂ).map_det D).symm
    rw [he]
    exact_mod_cast hD
  have he := congrArg Matrix.det g.property
  change (star (g.val : Matrix I I ℂ) * D.map (algebraMap ℝ ℂ) *
      (g.val : Matrix I I ℂ)).det = (D.map (algebraMap ℝ ℂ)).det at he
  rw [Matrix.det_mul, Matrix.det_mul, show star (g.val : Matrix I I ℂ) =
    (g.val : Matrix I I ℂ)ᴴ from rfl, Matrix.det_conjTranspose] at he
  have he' : conj (g.val : Matrix I I ℂ).det * (g.val : Matrix I I ℂ).det = 1 := by
    apply mul_right_cancel₀ hDC
    simpa only [starRingEnd_apply, one_mul, mul_assoc, mul_comm, mul_left_comm] using he
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, he']
  rfl

theorem unitary_realification_det_one (D : Matrix I I ℝ) (hD : D.det ≠ 0)
    (g : unitarySignatureGroup D) :
    (complexMatrixRealification (g.val : Matrix I I ℂ)).det = 1 := by
  rw [realification_det, unitary_signature_det_normSq D hD g]

theorem orthogonalWeightedGroup_det_one (D : Matrix I I ℝ) (hD : D.det ≠ 0)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (g : orthogonalWeightedGroup D c) :
    (g.val : Matrix (I ⊕ I) (I ⊕ I) ℝ).det = 1 := by
  obtain ⟨u, hu⟩ := (unitaryWeightedGroupHom_bijective D c hc).2 g
  have hu' : complexMatrixRealification (u.val : Matrix I I ℂ) =
      (g.val : Matrix (I ⊕ I) (I ⊕ I) ℝ) :=
    congrArg (fun a : orthogonalWeightedGroup D c ↦
      (a.val : Matrix (I ⊕ I) (I ⊕ I) ℝ)) hu
  rw [← hu']
  exact unitary_realification_det_one D hD ⟨u.val, u.property.1⟩

end ClassicalFPP.SectionSix
