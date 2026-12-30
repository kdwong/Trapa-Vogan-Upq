import ClassicalFPP.SectionFourCompactLeviComplexPoints
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section
open Matrix
open scoped Classical

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

theorem matrix_commute_real_diagonal_iff {I S : Type*}
    [Fintype I] [DecidableEq I] [CommRing S] [Algebra ℝ S]
    (M : Matrix I I S) (c : I → ℝ) :
    Commute M (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i))) ↔
      ∀ i j, c i ≠ c j → M i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun N : Matrix I I S ↦ N i j) h.eq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hs : (c i - c j) • M i j = 0 := by
      rw [sub_smul, Algebra.smul_def, Algebra.smul_def]
      exact sub_eq_zero.mpr (he.symm.trans (mul_comm _ _))
    exact (smul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr hij)
  · intro h
    apply (commute_iff_eq _ _).mpr
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : c i = c j
    · rw [hij]
      exact mul_comm _ _
    · rw [h i j hij]
      simp

variable (n : ℕ) (c : Fin n → ℝ)

/-- The original defining entries within one signed content level. -/
abbrev CompactLeviLevelEntry :=
  {p : Fin n × Fin n // c p.1 = c p.2}

abbrev CompactLeviLevelPolynomial := MvPolynomial (CompactLeviLevelEntry n c) ℂ

def compactLeviLevelGenericMatrix :
    Matrix (Fin n) (Fin n) (CompactLeviLevelPolynomial n c) :=
  fun i j ↦ if h : c i = c j then MvPolynomial.X ⟨(i, j), h⟩ else 0

theorem compactLeviLevelGenericMatrix_off_level (i j : Fin n) (h : c i ≠ c j) :
    compactLeviLevelGenericMatrix n c i j = 0 := by
  simp only [compactLeviLevelGenericMatrix, dif_neg h]

def compactLeviLevelIdentityEval : CompactLeviLevelPolynomial n c →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (fun p : CompactLeviLevelEntry n c ↦ if p.1.1 = p.1.2 then 1 else 0)

theorem compactLeviLevelGenericMatrix_identity :
    (compactLeviLevelGenericMatrix n c).map (compactLeviLevelIdentityEval n c) = 1 := by
  ext i j
  by_cases hij : c i = c j
  · simp [compactLeviLevelGenericMatrix, hij, compactLeviLevelIdentityEval, Matrix.one_apply]
  · have hne : i ≠ j := fun he ↦ hij (congrArg c he)
    simp [compactLeviLevelGenericMatrix, hij, Matrix.one_apply, hne]

theorem compactLeviLevel_determinant_ne_zero :
    (compactLeviLevelGenericMatrix n c).det ≠ 0 := by
  intro hz
  have he : compactLeviLevelIdentityEval n c
      (compactLeviLevelGenericMatrix n c).det = 1 := by
    exact (AlgHom.map_det (compactLeviLevelIdentityEval n c)
      (compactLeviLevelGenericMatrix n c)).trans
        ((congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.det)
          (compactLeviLevelGenericMatrix_identity n c)).trans (Matrix.det_one))
  exact one_ne_zero (he.symm.trans ((congrArg (compactLeviLevelIdentityEval n c) hz).trans
    (map_zero _)))

/-- The full coordinate algebra of invertible matrices preserving each
original signed level, including the determinant inverse. -/
abbrev CompactLeviLevelCoordinateAlgebra :=
  Localization.Away (compactLeviLevelGenericMatrix n c).det

instance compactLeviLevelCoordinateAlgebra_isDomain :
    IsDomain (CompactLeviLevelCoordinateAlgebra n c) :=
  Localization.Away.isDomain (compactLeviLevel_determinant_ne_zero n c)

def compactLeviLevelPolynomialMap :
    CompactLeviLevelPolynomial n c →ₐ[ℂ] CompactLeviLevelCoordinateAlgebra n c :=
  IsScalarTower.toAlgHom ℂ (CompactLeviLevelPolynomial n c)
    (CompactLeviLevelCoordinateAlgebra n c)

def compactLeviLevelUniversal :
    Matrix.GeneralLinearGroup (Fin n) (CompactLeviLevelCoordinateAlgebra n c) :=
  Matrix.GeneralLinearGroup.mk''
    ((compactLeviLevelGenericMatrix n c).map (compactLeviLevelPolynomialMap n c))
    (by
      have hu : IsUnit (compactLeviLevelPolynomialMap n c
          (compactLeviLevelGenericMatrix n c).det) :=
        IsLocalization.Away.algebraMap_isUnit
          (x := (compactLeviLevelGenericMatrix n c).det)
      have hm : ((compactLeviLevelGenericMatrix n c).map
          (compactLeviLevelPolynomialMap n c)).det =
        compactLeviLevelPolynomialMap n c (compactLeviLevelGenericMatrix n c).det :=
          (AlgHom.map_det (compactLeviLevelPolynomialMap n c)
            (compactLeviLevelGenericMatrix n c)).symm
      exact hm.symm ▸ hu)

theorem compactLeviLevelUniversal_matrix :
    (compactLeviLevelUniversal n c).val =
      (compactLeviLevelGenericMatrix n c).map (compactLeviLevelPolynomialMap n c) := rfl

theorem compactLeviLevelUniversal_commute :
    Commute (compactLeviLevelUniversal n c).val
      (Matrix.diagonal (fun i ↦ algebraMap ℝ (CompactLeviLevelCoordinateAlgebra n c) (c i))) := by
  apply (matrix_commute_real_diagonal_iff _ c).mpr
  intro i j hij
  change compactLeviLevelPolynomialMap n c (compactLeviLevelGenericMatrix n c i j) = 0
  rw [compactLeviLevelGenericMatrix_off_level n c i j hij, map_zero]

end ClassicalFPP.SectionFour
