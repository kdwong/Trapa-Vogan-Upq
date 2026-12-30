import ClassicalFPP.SectionFourRankOneCartanEvaluation
import ClassicalFPP.SectionFourMatrixHighestCoefficient
import ClassicalFPP.SectionFourMatrixInfinitesimalProjection

/-! The affine simple-reflection identity for the full general linear
Cartan projection. Central diagonal directions are retained. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsLieAbelian (matrixDiagonalLie r) :=
  ⟨fun X Y ↦ Subtype.ext (matrix_lie_eq_zero_of_isDiag X.property Y.property)⟩

variable (n : ℕ)
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M

private theorem diagonal_le_lower : matrixDiagonalLie (n + 1) ≤ matrixLowerLie (n + 1) := by
  intro X hX
  exact (matrixLowerLie_mem_iff _ X).mpr (fun i j hij ↦ hX hij.ne)

private theorem strictLower_le_lower : matrixLowerStrictLie (n + 1) ≤ matrixLowerLie (n + 1) := by
  intro X hX
  exact (matrixLowerLie_mem_iff _ X).mpr (fun i j hij ↦ hX i j hij.le)

private theorem lower_eq_diagonal_sup :
    (matrixLowerLie (n + 1)).toSubmodule =
      (matrixDiagonalLie (n + 1)).toSubmodule ⊔ (matrixLowerStrictLie (n + 1)).toSubmodule := by
  apply le_antisymm
  · intro X hX
    obtain ⟨D, F, he⟩ := matrixLower_decompose (n + 1) ⟨X, hX⟩
    exact Submodule.mem_sup.mpr ⟨D, D.property, F, F.property, he.symm⟩
  · exact sup_le (diagonal_le_lower n) (strictLower_le_lower n)

private theorem diagonal_disjoint_lower :
    Disjoint (matrixDiagonalLie (n + 1)).toSubmodule (matrixLowerStrictLie (n + 1)).toSubmodule := by
  apply Submodule.disjoint_def.mpr
  intro X hD hL
  ext i j
  by_cases hij : i = j
  · subst j; exact hL i i le_rfl
  · exact hD hij

private def lowerExceptSimple (a : Fin n) : Submodule ℂ M :=
  (matrixUpperExceptSimple n a).comap (matrixNegativeTranspose (n + 1)).toLinearMap

private theorem lowerExceptSimple_le (a : Fin n) :
    lowerExceptSimple n a ≤ (matrixLowerStrictLie (n + 1)).toSubmodule := by
  intro X hX i j hij
  have hu := (matrixUpperStrictLie_mem_iff (n + 1) _).mp hX.1 j i hij
  change -X i j = 0 at hu
  exact neg_eq_zero.mp hu

private theorem lowerExceptSimple_span (a : Fin n) :
    (matrixLowerStrictLie (n + 1)).toSubmodule ≤
      ℂ ∙ (matrixNegativeSimple n a : M) ⊔ lowerExceptSimple n a := by
  intro X hX
  let c := X a.succ a.castSucc
  let E : M := matrixNegativeSimple n a
  refine Submodule.mem_sup.mpr ⟨c • E,
    Submodule.smul_mem _ c (Submodule.mem_span_singleton_self E), X - c • E, ?_, by abel⟩
  change matrixNegativeTranspose (n + 1) (X - c • E) ∈ matrixUpperExceptSimple n a
  constructor
  · apply (matrixUpperStrictLie_mem_iff (n + 1) _).mpr
    intro i j hji
    change -(X j i - c * E j i) = 0
    have hE : E j i = 0 := (matrixNegativeSimple n a).property j i hji
    rw [hX j i hji, hE, mul_zero, sub_self, neg_zero]
  · change -(X a.succ a.castSucc - c * E a.succ a.castSucc) = 0
    simp [c, E, matrixNegativeSimple]

private theorem lowerExceptSimple_lie (a : Fin n) (X : M)
    (hX : X ∈ lowerExceptSimple n a) :
    ⁅(matrixPositiveSimple n a : M), X⁆ ∈ lowerExceptSimple n a := by
  have he : matrixNegativeTranspose (n + 1) ⁅(matrixPositiveSimple n a : M), X⁆ =
      -⁅(matrixNegativeSimple n a : M), matrixNegativeTranspose (n + 1) X⁆ := by
    rw [LieEquiv.map_lie]
    simp only [matrixPositiveSimple, matrixNegativeSimple, matrixNegativeTranspose_single, neg_lie]
  change matrixNegativeTranspose (n + 1) ⁅(matrixPositiveSimple n a : M), X⁆ ∈ matrixUpperExceptSimple n a
  rw [he]
  exact (matrixUpperExceptSimple n a).neg_mem (matrixUpperExceptSimple_lie n a _ hX)

/-- The lower Cartan projection has equal evaluations at two Cartan
characters related by the affine reflection in a negative simple root.
The full diagonal Cartan, including its scalar center, is used. -/
theorem matrixCartanEvaluation_affine_adjacent (a : Fin n)
    (π : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie (n + 1)))
    (hπ : IsMatrixLowerCartanProjection (n + 1) π)
    (χ ψ : matrixDiagonalLie (n + 1) →ₗ⁅ℂ⁆ ℂ)
    (hψ : ∀ T, ψ T = χ T +
      (1 - χ (matrixCoroot (n + 1) a.succ a.castSucc)) *
        matrixDiagonalDifference (n + 1) a.succ a.castSucc T) :
    (UniversalEnvelopingAlgebra.lift ℂ χ).comp π =
      (UniversalEnvelopingAlgebra.lift ℂ ψ).comp π := by
  let H := matrixCoroot (n + 1) a.succ a.castSucc
  let α := matrixDiagonalDifference (n + 1) a.succ a.castSucc
  have hα : α H = 2 := matrixDiagonalDifference_coroot _ _ _ a.castSucc_lt_succ.ne.symm
  have hFE : ⁅(matrixPositiveSimple n a : M), (matrixNegativeSimple n a : M)⁆ = -(H : M) := by
    have he := (TauCeti.isSl2Triple_matrix_single (S := ℂ) a.castSucc a.succ a.castSucc_lt_succ.ne).lie_e_f
    rw [matrixCoroot_coe]
    change ⁅Matrix.single a.castSucc a.succ (1 : ℂ), Matrix.single a.succ a.castSucc 1⁆ = _
    exact he.trans (by abel)
  have hFT (T : matrixDiagonalLie (n + 1)) :
      ⁅(matrixPositiveSimple n a : M), (T : M)⁆ = α T • (matrixPositiveSimple n a : M) := by
    rw [← lie_skew]
    change -⁅(T : M), Matrix.single a.castSucc a.succ (1 : ℂ)⁆ = _
    rw [matrixDiagonal_lie_single]
    change -((T.val a.castSucc a.castSucc - T.val a.succ a.succ) • _) = _
    rw [← neg_smul]
    congr 1
    change -(T.val a.castSucc a.castSucc - T.val a.succ a.succ) = _
    exact neg_sub _ _
  have hF : matrixPositiveSimple n a ≠ 0 := by
    intro he
    have h := congrArg (fun X : matrixUpperStrictLie (n + 1) ↦ X.val a.castSucc a.succ) he
    norm_num [matrixPositiveSimple] at h
  ext z
  apply cartan_evaluations_eq_of_affine_reflection H α hα (π z) ?_ χ ψ hψ
  intro m χ₁ ψ₁ hχ₁ hψ₁
  obtain ⟨κ, hκh, hκp⟩ := exists_lieCharacter_of_cartan_sup_positive
    (matrixDiagonalLie (n + 1)) (matrixLowerStrictLie (n + 1)) (matrixLowerLie (n + 1))
    (diagonal_le_lower n) (strictLower_le_lower n) (lower_eq_diagonal_sup n)
    (diagonal_disjoint_lower n) (matrixDiagonal_normalizes_lower (n + 1)) χ₁
  exact rankOne_cartan_evaluations_eq_of_integral
    (matrixDiagonalLie (n + 1)) (matrixLowerStrictLie (n + 1)) (matrixLowerLie (n + 1))
    (matrixUpperStrictLie (n + 1)) (diagonal_le_lower n) (strictLower_le_lower n)
    (matrix_opposite_triangular_isCompl (n + 1)).symm H (matrixNegativeSimple n a)
    (matrixPositiveSimple n a) hF α hα hFE hFT
    (lowerExceptSimple n a) (lowerExceptSimple_le n a) (lowerExceptSimple_span n a)
    (lowerExceptSimple_lie n a) χ₁ ψ₁ κ hκh hκp m hχ₁ hψ₁ z (π z) (hπ z)

end ClassicalFPP.SectionFour
