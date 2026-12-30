import ClassicalFPP.SectionFourSymplecticCompactGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPhaseWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential

/-! Comparison of the original real compact matrix action with the
complex symplectic coordinates and the conjugate phase convention. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "KR" => symplecticOrthogonalSubgroup I
local notation "KC" => symplecticComplexCompact (I := I)

/-- The symplectic change of coordinates on a matrix commuting with the
standard complex structure. -/
theorem symplecticCayley_compact_blocks (A B : M) :
    symplecticCayleyInverse I * Matrix.fromBlocks A (-B) B A *
        symplecticCayleyMatrix I =
      Matrix.fromBlocks (A + Complex.I • B) 0 0 (A - Complex.I • B) := by
  simp only [symplecticCayleyInverse, symplecticCayleyMatrix,
    Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.mul_neg, Matrix.neg_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Extension of the entries of an original real compact symplectic
matrix to the complex numbers. -/
def symplecticRealCompactInclusion : KR →* KC where
  toFun g :=
    ⟨⟨g.val.val.map (algebraMap ℝ ℂ),
      SymplecticGroup.map_mem g.val.property (algebraMap ℝ ℂ)⟩, by
      apply (mem_symplecticComplexCompact_iff _).mpr
      have ho := (Matrix.mem_orthogonalGroup_iff' _ _).mp g.property
      change (g.val.val.map (algebraMap ℝ ℂ)).transpose *
        g.val.val.map (algebraMap ℝ ℂ) = 1
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ho]
      exact Matrix.map_one _ (map_zero (algebraMap ℝ ℂ))
        (map_one (algebraMap ℝ ℂ))⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_one (algebraMap ℝ ℂ).mapMatrix
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_mul (algebraMap ℝ ℂ).mapMatrix g.val.val h.val.val

theorem symplecticRealCompactInclusion_matrix (g : KR) :
    (symplecticRealCompactInclusion g).val.val =
      g.val.val.map (algebraMap ℝ ℂ) := rfl

/-- The compact coordinates obtained from the symplectic change of basis
are the original coordinates x+iy, rather than x-iy. -/
theorem symplecticRealCompact_coordinate (g : KR) :
    (symplecticComplexCompactEquiv (symplecticRealCompactInclusion g)).val =
      symplecticOrthogonalComplexMatrix g := by
  have hb : g.val.val.map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (g.val.val.toBlocks₁₁.map (algebraMap ℝ ℂ))
        (-(g.val.val.toBlocks₂₁.map (algebraMap ℝ ℂ)))
        (g.val.val.toBlocks₂₁.map (algebraMap ℝ ℂ))
        (g.val.val.toBlocks₁₁.map (algebraMap ℝ ℂ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simp [Matrix.map_apply, Matrix.fromBlocks, Matrix.toBlocks₂₁,
        (symplecticOrthogonal_column_pair g i j).2]
    · rfl
    · exact congrArg Complex.ofReal (symplecticOrthogonal_column_pair g i j).1
  change (symplecticCayleyGroup (symplecticRealCompactInclusion g).val).val.toBlocks₁₁ = _
  rw [symplecticCayleyGroup_apply, symplecticRealCompactInclusion_matrix]
  rw [hb, symplecticCayley_compact_blocks]
  rfl

/-- The actual compact action used in the phase convention. -/
def symplecticRealCompactConjugate : KR →* Matrix.GeneralLinearGroup I ℂ :=
  (typeCConjugateComplexMatrix (ι := I)).toHomUnits

/-- In the phase convention the compact defining representation is the
contragredient of the defining representation in the symplectic coordinates. -/
theorem symplecticRealCompact_conjugate_inverse (g : KR) :
    ((symplecticRealCompactConjugate g)⁻¹).val =
      (symplecticComplexCompactEquiv (symplecticRealCompactInclusion g)).val.transpose := by
  rw [symplecticRealCompact_coordinate]
  change typeCConjugateComplexMatrix g⁻¹ = (symplecticOrthogonalComplexMatrix g).transpose
  rw [typeCConjugateComplexMatrix_inv]
  ext i j
  change star (star (symplecticOrthogonalComplexMatrix g j i)) = _
  exact star_star _

theorem symplecticRealCompact_coordinate_inverse (g : KR) :
    ((symplecticComplexCompactEquiv (symplecticRealCompactInclusion g))⁻¹).val =
      (symplecticRealCompactConjugate g).val.transpose := by
  have h := symplecticRealCompact_conjugate_inverse g⁻¹
  rw [map_inv, map_inv, map_inv, inv_inv] at h
  exact (congrArg Matrix.transpose h).symm.trans (Matrix.transpose_transpose _)

/-- The upper symmetric summand is the dual symmetric square in the
original conjugate phase coordinates. -/
theorem symplecticRealCompact_upper_congruence (g : KR) (B : symmetricMatrices I) :
    symmetricCongruence
        (symplecticComplexCompactEquiv (symplecticRealCompactInclusion g)).val B =
      dualSymmetricCongruence (symplecticRealCompactConjugate g) B := by
  apply Subtype.ext
  change _ = ((symplecticRealCompactConjugate g)⁻¹).val.transpose * B.val *
    ((symplecticRealCompactConjugate g)⁻¹).val
  rw [symplecticRealCompact_conjugate_inverse, Matrix.transpose_transpose]
  rfl

/-- The lower symmetric summand is the symmetric square in the original
conjugate phase coordinates. -/
theorem symplecticRealCompact_lower_congruence (g : KR) (B : symmetricMatrices I) :
    dualSymmetricCongruence
        (symplecticComplexCompactEquiv (symplecticRealCompactInclusion g)) B =
      symmetricCongruence (symplecticRealCompactConjugate g).val B := by
  apply Subtype.ext
  change ((symplecticComplexCompactEquiv (symplecticRealCompactInclusion g))⁻¹).val.transpose *
      B.val * ((symplecticComplexCompactEquiv (symplecticRealCompactInclusion g))⁻¹).val = _
  rw [symplecticRealCompact_coordinate_inverse, Matrix.transpose_transpose]
  rfl

/-- The original upper noncompact summand carries the dual symmetric
square of the original compact defining action in the phase convention. -/
theorem symplecticRealCompact_upper_action (g : KR) (B : symmetricMatrices I) :
    symplecticCayleyInverse I *
      ((symplecticRealCompactInclusion g).val.val *
        (symplecticCayley.symm (symplecticUpper B)).val *
        (symplecticRealCompactInclusion g⁻¹).val.val) * symplecticCayleyMatrix I =
      (symplecticUpper
        (dualSymmetricCongruence (symplecticRealCompactConjugate g) B)).val := by
  rw [map_inv]
  rw [symplecticComplexCompact_upper_action, symplecticRealCompact_upper_congruence]

/-- The original lower noncompact summand carries the symmetric square
of the original compact defining action in the phase convention. -/
theorem symplecticRealCompact_lower_action (g : KR) (B : symmetricMatrices I) :
    symplecticCayleyInverse I *
      ((symplecticRealCompactInclusion g).val.val *
        (symplecticCayley.symm (symplecticLower B)).val *
        (symplecticRealCompactInclusion g⁻¹).val.val) * symplecticCayleyMatrix I =
      (symplecticLower
        (symmetricCongruence (symplecticRealCompactConjugate g).val B)).val := by
  rw [map_inv]
  rw [symplecticComplexCompact_lower_action, symplecticRealCompact_lower_congruence]

/-- The coordinate phases in the symplectic coordinates have their
original positive phase signs. -/
theorem symplecticRealCompact_coordinate_phases (t : I → ℝ) :
    (symplecticComplexCompactEquiv
      (symplecticRealCompactInclusion (typeCCompactPhases (Multiplicative.ofAdd t)))).val =
      Matrix.diagonal (fun j ↦ (Real.cos (t j) : ℂ) + Complex.I * (Real.sin (t j) : ℂ)) := by
  rw [symplecticRealCompact_coordinate]
  exact symplecticOrthogonalComplexMatrix_coordinateRotations t

/-- Negative transpose is the infinitesimal comparison between the two
compact coordinate conventions. -/
theorem symplecticCompact_tangent_conjugate (A B : M)
    (hA : A.transpose = -A) (hB : B.transpose = B) :
    A - Complex.I • B = -(A + Complex.I • B).transpose := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, hA, hB]
  simp [sub_eq_add_neg]
  abel

end ClassicalFPP.SectionFour
