import ClassicalFPP.SectionFourOriginalPhaseCoordinates
import ClassicalFPP.SectionFourOriginalEigenCoordinates
import ClassicalFPP.SectionFourTransfer

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "N" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ

local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

def originalRealCartanRotation : spR :=
  ⟨weightedRotation c, by
    change weightedRotation c ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin r) ℝ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (weightedRotation c).transpose * Matrix.J (Fin r) ℝ =
      Matrix.J (Fin r) ℝ * (-(weightedRotation c))
    simp [weightedRotation, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]⟩

theorem originalRealCartanRotation_skew :
    -(originalRealCartanRotation r c).val.transpose = (originalRealCartanRotation r c).val := by
  change -(weightedRotation c).transpose = weightedRotation c
  simp [weightedRotation, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- The original imaginary compact grading in the native phase. -/
def originalNativeParameterElement : g := Complex.I ⊗ₜ[ℝ] originalRealCartanRotation r c

theorem originalNativeParameterElement_matrix :
    (symplecticComplexification (originalNativeParameterElement r c)).val =
      Complex.I • (weightedRotation c).map (algebraMap ℝ ℂ) := by
  rw [originalNativeParameterElement, symplecticComplexification_tmul]
  rfl

private theorem cayley_weighted_rotation :
    symplecticCayleyInverse (Fin r) * (weightedRotation c).map (algebraMap ℝ ℂ) *
      symplecticCayleyMatrix (Fin r) =
        (symplecticLevi (Complex.I • Matrix.diagonal (fun i ↦ (c i : ℂ)))).val := by
  have hW : (weightedRotation c).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks 0 (-(Matrix.diagonal (fun i ↦ (c i : ℂ))))
        (Matrix.diagonal (fun i ↦ (c i : ℂ))) 0 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [weightedRotation, Matrix.fromBlocks, Matrix.diagonal_apply, hij]
  rw [hW]
  change _ = Matrix.fromBlocks (Complex.I • Matrix.diagonal (fun i ↦ (c i : ℂ))) 0 0
    (-(Complex.I • Matrix.diagonal (fun i ↦ (c i : ℂ))).transpose)
  simp only [symplecticCayleyInverse, symplecticCayleyMatrix, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    Matrix.transpose_smul, Matrix.diagonal_transpose]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    norm_num [Matrix.fromBlocks, Matrix.diagonal_apply, hij, Complex.ext_iff] <;> ring

/-- The actual native Cartan coordinates of the original grading are c,
with no additional change of sign or scalar. -/
theorem originalNativeParameterElement_coordinates :
    (originalNativeSymplecticMatrixCoordinates r).lie (originalNativeParameterElement r c) =
      symplecticLevi (Matrix.diagonal (fun i ↦ (c i : ℂ))) := by
  have hr : symplecticCayley (symplecticRealInclusion (originalRealCartanRotation r c)) =
      symplecticLevi (Complex.I • Matrix.diagonal (fun i ↦ (c i : ℂ))) := by
    apply Subtype.ext
    rw [symplecticCayley_apply]
    exact cayley_weighted_rotation r c
  change symplecticPhaseLieEquiv (symplecticCayley
    (symplecticComplexification (Complex.I ⊗ₜ[ℝ] originalRealCartanRotation r c))) = _
  have hs : Complex.I • symplecticLevi (Complex.I • Matrix.diagonal (fun i ↦ (c i : ℂ))) =
      symplecticLevi (-Matrix.diagonal (fun i ↦ (c i : ℂ))) :=
    (map_smul symplecticLevi Complex.I (Complex.I • Matrix.diagonal (fun i ↦ (c i : ℂ)))).symm.trans
      (congrArg symplecticLevi (by simp [smul_smul, Complex.I_sq]))
  rw [symplecticComplexification_tmul, map_smul, hr, hs,
    symplecticPhaseLieEquiv_Levi, symplecticPhaseMatrixLieEquiv_apply]
  congr 1
  simp [smul_smul, Complex.I_sq]

theorem originalNativeParameterElement_compact :
    originalNativeParameterElement r c ∈ (originalSymplecticCartanPair r).k := by
  apply (cartan_compact_iff_theta_fixed (originalSymplecticCartanPair r) _).mpr
  change complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin r))
    (Complex.I ⊗ₜ[ℝ] originalRealCartanRotation r c) = _
  rw [complexificationLieEquiv_tmul]
  have hr : symplecticNegativeTranspose (originalRealCartanRotation r c) =
      originalRealCartanRotation r c := Subtype.ext (originalRealCartanRotation_skew r c)
  rw [hr]
  rfl

theorem originalNativeParameterElement_conjugation :
    complexificationConjugation spR (originalNativeParameterElement r c) =
      -originalNativeParameterElement r c := by
  rw [originalNativeParameterElement, complexificationConjugation_tmul, Complex.conj_I,
    TensorProduct.neg_tmul]

/-- The centralizer of the original native grading is precisely the
already constructed original rotation Levi, including zero coordinates. -/
theorem originalNativeParameterElement_centralizer (Y : g) :
    ⁅originalNativeParameterElement r c, Y⁆ = 0 ↔ Y ∈ originalRotationLeviLie r c := by
  let e := symplecticComplexification (I := Fin r)
  have he : ⁅originalNativeParameterElement r c, Y⁆ = 0 ↔
      (e ⁅originalNativeParameterElement r c, Y⁆).val = 0 := by
    constructor
    · intro h
      rw [h, map_zero]
      rfl
    · intro h
      apply e.injective
      apply Subtype.ext
      exact h
  have hm : (e ⁅originalNativeParameterElement r c, Y⁆).val =
      Complex.I • ((weightedRotation c).map (algebraMap ℝ ℂ) * (e Y).val -
        (e Y).val * (weightedRotation c).map (algebraMap ℝ ℂ)) := by
    rw [LieEquiv.map_lie]
    change (e (originalNativeParameterElement r c)).val * (e Y).val -
      (e Y).val * (e (originalNativeParameterElement r c)).val = _
    rw [originalNativeParameterElement_matrix, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [he, hm, mem_originalRotationLeviLie_matrix]
  constructor
  · intro h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left Complex.I_ne_zero)
  · intro h
    rw [h.eq, sub_self, smul_zero]

def originalContentGrading {n : ℕ} (μ : Fin n → ℤ) :=
  originalNativeParameterElement n (signedContent μ)

theorem originalContentGrading_coordinates {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (c : Fin n → ℝ) (hc : IsCompactParameter μ c) :
    (originalNativeSymplecticMatrixCoordinates n).lie (originalContentGrading μ) =
      symplecticLevi (Matrix.diagonal (fun i ↦ (c i : ℂ))) := by
  rw [(compactParameter_iff_signedContent μ hμ c).mp hc]
  exact originalNativeParameterElement_coordinates n (signedContent μ)

theorem originalContentGrading_centralizer {n : ℕ} (μ : Fin n → ℤ)
    (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    ⁅originalContentGrading μ, Y⁆ = 0 ↔ Y ∈ originalRotationLeviLie n (signedContent μ) :=
  originalNativeParameterElement_centralizer n (signedContent μ) Y

end ClassicalFPP.SectionFour
