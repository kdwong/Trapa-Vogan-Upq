import ClassicalFPP.HighestGradingCoinvariants
import ClassicalFPP.SectionFourMatrixHighestModule

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [hρ : LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [hV : LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [hirr : LieModule.IsIrreducible ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]

local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

include hρ hV hirr

/-- The standard matrix highest-vector equations imply the actual grading
decomposition and maximality for every dominant real diagonal. No Hermitian
form or additional homogeneous-generation hypothesis is imposed. -/
theorem matrixHighest_diagonalGrading (μ : Fin (n + 1) → ℂ)
    (c : Fin (n + 1) → ℝ) (hc : Antitone c) (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) μ H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) :
    let G : M := Matrix.diagonal (fun i ↦ (c i : ℂ))
    let z : ℂ := ∑ i, μ i * (c i : ℂ)
    (⨆ t : ℂ, (LieModule.toEnd ℂ M V G).eigenspace t) = ⊤ ∧
      (LieModule.toEnd ℂ M V G).eigenspace z ≠ ⊥ ∧
      ∀ t : ℂ, z.re < t.re → (LieModule.toEnd ℂ M V G).eigenspace t = ⊥ := by
  let G : M := Matrix.diagonal (fun i ↦ (c i : ℂ))
  let z : ℂ := ∑ i, μ i * (c i : ℂ)
  let α (p : MatrixLowerIndex (n + 1)) : ℂ := (c p.val.2 : ℂ) - (c p.val.1 : ℂ)
  have hα (p : MatrixLowerIndex (n + 1)) : 0 ≤ (α p).re := by
    simpa only [α, Complex.sub_re, Complex.ofReal_re] using sub_nonneg.mpr (hc p.property.le)
  have hn : (matrixLowerStrictLie (n + 1)).toSubmodule ≤
      ⨆ p, (LieModule.toEnd ℂ M M G).eigenspace (-α p) := by
    intro X hX
    let X' : matrixLowerStrictLie (n + 1) := ⟨X, hX⟩
    let i : matrixLowerStrictLie (n + 1) →ₗ[ℂ] M :=
      (matrixLowerStrictLie (n + 1)).incl.toLinearMap
    have he : (∑ p, (matrixLowerBasis (n + 1)).repr X' p •
        (matrixLowerBasis (n + 1) p : M)) = X := by
      change (∑ p, (matrixLowerBasis (n + 1)).repr X' p • i (matrixLowerBasis (n + 1) p)) = i X'
      simpa only [map_sum, map_smul] using congrArg i ((matrixLowerBasis (n + 1)).sum_repr X')
    rw [← he]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem p
    apply Module.End.mem_eigenspace_iff.mpr
    simpa [G, α, matrixLowerWeight, neg_sub] using
      matrixLowerBasis_weight (n + 1) p ⟨G, Matrix.isDiag_diagonal _⟩
  have hGv : ⁅G, v⁆ = z • v := by
    have h := hD ⟨G, Matrix.isDiag_diagonal _⟩
    change ⁅G, v⁆ = (∑ i, μ i * G i i) • v at h
    simpa only [G, Matrix.diagonal_apply_eq] using h
  have hbv : ∀ Y ∈ matrixUpperLie (n + 1), ∃ a : ℂ, ⁅Y, v⁆ = a • v := by
    intro Y hY
    exact ⟨matrixUpperWeight (n + 1) μ ⟨Y, hY⟩,
      matrix_upper_eigen_of_highest μ v hD (matrix_positive_annihilates_of_units v hE) ⟨Y, hY⟩⟩
  exact ⟨eigenspaces_eq_top_of_complementary_eigenvector _ _
      (matrix_triangular_isCompl (n + 1)).sup_eq_top G α hn z v hv hGv hbv,
    maximalEigenspace_of_nonnegative_lowering_weights _ _
      (matrix_triangular_isCompl (n + 1)).sup_eq_top G α hn z v hv hGv hbv hα⟩

end ClassicalFPP.SectionFour
