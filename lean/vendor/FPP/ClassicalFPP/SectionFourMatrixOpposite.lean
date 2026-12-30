import ClassicalFPP.SectionFourMatrixHighestComparison

noncomputable section
open Matrix LieAlgebra LieModule
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The negative transpose automorphism exchanges the two triangular
nilpotent subalgebras of the general linear Lie algebra. -/
def matrixNegativeTranspose : M ≃ₗ⁅ℂ⁆ M where
  toFun X := -X.transpose
  invFun X := -X.transpose
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by simp only [Matrix.transpose_add]; abel
  map_smul' c X := by simp
  map_lie' := by
    intro X Y
    change -(X * Y - Y * X).transpose =
      (-X.transpose) * (-Y.transpose) - (-Y.transpose) * (-X.transpose)
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, neg_mul_neg]
    abel

@[simp] theorem matrixNegativeTranspose_single (i j : Fin n) :
    matrixNegativeTranspose n (Matrix.single i j (1 : ℂ)) = -Matrix.single j i 1 := by
  change -(Matrix.single i j (1 : ℂ)).transpose = -Matrix.single j i 1
  rw [Matrix.transpose_single]

def matrixUpperStrictLie : LieSubalgebra ℂ M :=
  (matrixLowerStrictLie n).comap (matrixNegativeTranspose n).toLieHom

theorem matrixUpperStrictLie_mem_iff (X : M) :
    X ∈ matrixUpperStrictLie n ↔ ∀ i j : Fin n, j ≤ i → X i j = 0 := by
  change (∀ i j : Fin n, i ≤ j → (-X.transpose) i j = 0) ↔ _
  simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_eq_zero]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

theorem matrixUpperStrict_le_upper : matrixUpperStrictLie n ≤ matrixUpperLie n := by
  intro X hX i j hji
  exact (matrixUpperStrictLie_mem_iff n X).mp hX i j hji.le

def matrixUpperStrictCoordinates : matrixUpperStrictLie n ≃ₗ[ℂ]
    (MatrixLowerIndex n → ℂ) where
  toFun X p := X.val p.val.2 p.val.1
  invFun a := ⟨fun i j ↦ if h : i < j then a ⟨(j, i), h⟩ else 0,
    (matrixUpperStrictLie_mem_iff n _).mpr (fun i j hij ↦ dif_neg (not_lt_of_ge hij))⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change (if _ : i < j then X.val i j else 0) = X.val i j
    by_cases hij : i < j
    · simp only [dif_pos hij]
    · rw [dif_neg hij]
      exact ((matrixUpperStrictLie_mem_iff n X.val).mp X.property i j (le_of_not_gt hij)).symm
  right_inv a := by funext p; exact dif_pos p.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixUpperStrictBasis : Module.Basis (MatrixLowerIndex n) ℂ (matrixUpperStrictLie n) :=
  (Pi.basisFun ℂ (MatrixLowerIndex n)).map (matrixUpperStrictCoordinates n).symm

theorem matrixUpperStrictBasis_single (p : MatrixLowerIndex n) :
    (matrixUpperStrictBasis n p : M) = Matrix.single p.val.2 p.val.1 1 := by
  change (fun i j ↦ if h : i < j then
    (Pi.basisFun ℂ (MatrixLowerIndex n) p) ⟨(j, i), h⟩ else 0) = _
  ext i j
  simp only [Pi.basisFun_apply, Pi.single_apply, Matrix.single_apply]
  by_cases hij : i < j
  · rw [dif_pos hij]
    have he : (⟨(j, i), hij⟩ : MatrixLowerIndex n) = p ↔ p.val.2 = i ∧ p.val.1 = j := by
      constructor
      · intro he; rw [← he]; exact ⟨rfl, rfl⟩
      · rintro ⟨hi, hj⟩; exact Subtype.ext (Prod.ext hj.symm hi.symm)
    simp only [he]
  · rw [dif_neg hij]
    have he : ¬(p.val.2 = i ∧ p.val.1 = j) := by
      rintro ⟨rfl, rfl⟩
      exact hij p.property
    rw [if_neg he]

theorem matrixUpperStrictBasis_weight (p : MatrixLowerIndex n) (H : matrixDiagonalLie n) :
    ⁅(H : M), (matrixUpperStrictBasis n p : M)⁆ =
      -matrixLowerWeight n p H • (matrixUpperStrictBasis n p : M) := by
  rw [matrixUpperStrictBasis_single, matrixDiagonal_lie_single]
  congr 1
  change H.val p.val.2 p.val.2 - H.val p.val.1 p.val.1 =
    -(H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2)
  ring

theorem matrixUpper_decompose (X : matrixUpperLie n) :
    ∃ D : matrixDiagonalLie n, ∃ E : matrixUpperStrictLie n, (X : M) = (D : M) + (E : M) := by
  let D := matrixDiagonalParameter n X.val.diag
  refine ⟨D, ⟨X.val - D.val, (matrixUpperStrictLie_mem_iff n _).mpr ?_⟩, ?_⟩
  · intro i j hji
    change X.val i j - (Matrix.diagonal X.val.diag) i j = 0
    rcases hji.eq_or_lt with h | h
    · subst j; simp
    · rw [X.property i j h, Matrix.diagonal_apply_ne X.val.diag h.ne.symm, sub_self]
  · dsimp only
    abel

end ClassicalFPP.SectionFour
