import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaPresentation
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaPBWWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalLieCartan
import Mathlib.LinearAlgebra.Matrix.Basis
import ClassicalFPP.SectionFourDiagonalLie

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem upper_mul {X Y : M}
    (hX : ∀ i j, j < i → X i j = 0) (hY : ∀ i j, j < i → Y i j = 0) :
    ∀ i j, j < i → (X * Y) i j = 0 := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k < i
  · rw [hX i k hki, zero_mul]
  · rw [hY k j (lt_of_lt_of_le hji (le_of_not_gt hki)), mul_zero]

private theorem lowerStrict_mul {X Y : M}
    (hX : ∀ i j, i ≤ j → X i j = 0) (hY : ∀ i j, i ≤ j → Y i j = 0) :
    ∀ i j, i ≤ j → (X * Y) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i ≤ k
  · rw [hX i k hik, zero_mul]
  · rw [hY k j ((le_of_lt (lt_of_not_ge hik)).trans hij), mul_zero]

/-- The upper triangular Borel in the complex general linear Lie algebra. -/
def matrixUpperLie : LieSubalgebra ℂ M where
  carrier := {X | ∀ i j, j < i → X i j = 0}
  zero_mem' := by change ∀ i j : Fin n, j < i → (0 : M) i j = 0; intros; rfl
  add_mem' := by
    intro X Y hX hY i j hij
    change X i j + Y i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' := by intro c X hX i j hij; change c * X i j = 0; rw [hX i j hij, mul_zero]
  lie_mem' := by
    intro X Y hX hY i j hij
    change (X * Y) i j - (Y * X) i j = 0
    rw [upper_mul n hX hY i j hij, upper_mul n hY hX i j hij, sub_self]

/-- The strictly lower triangular nilpotent subalgebra. -/
def matrixLowerStrictLie : LieSubalgebra ℂ M where
  carrier := {X | ∀ i j, i ≤ j → X i j = 0}
  zero_mem' := by change ∀ i j : Fin n, i ≤ j → (0 : M) i j = 0; intros; rfl
  add_mem' := by
    intro X Y hX hY i j hij
    change X i j + Y i j = 0
    rw [hX i j hij, hY i j hij, add_zero]
  smul_mem' := by intro c X hX i j hij; change c * X i j = 0; rw [hX i j hij, mul_zero]
  lie_mem' := by
    intro X Y hX hY i j hij
    change (X * Y) i j - (Y * X) i j = 0
    rw [lowerStrict_mul n hX hY i j hij, lowerStrict_mul n hY hX i j hij, sub_self]

def matrixDiagonalLie : LieSubalgebra ℂ M where
  carrier := {X | X.IsDiag}
  zero_mem' := Matrix.isDiag_zero
  add_mem' := fun hX hY ↦ hX.add hY
  smul_mem' := fun c _ hX ↦ hX.smul c
  lie_mem' := fun hX hY ↦ (matrix_lie_eq_zero_of_isDiag hX hY).symm ▸ Matrix.isDiag_zero

def matrixDiagonalParameter (a : Fin n → ℂ) : matrixDiagonalLie n :=
  ⟨Matrix.diagonal a, Matrix.isDiag_diagonal a⟩

theorem matrixDiagonal_le_upper : matrixDiagonalLie n ≤ matrixUpperLie n := by
  intro X hX i j hji
  exact hX (ne_of_gt hji)

theorem matrixUpper_mul_diagonal (X Y : matrixUpperLie n) (i : Fin n) :
    (X.val * Y.val) i i = X.val i i * Y.val i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [X.property i j h, zero_mul]
    · rw [Y.property j i h, mul_zero]
  · simp

def matrixUpperWeight (μ : Fin n → ℂ) : Module.Dual ℂ (matrixUpperLie n) where
  toFun X := ∑ i, μ i * X.val i i
  map_add' := by intro X Y; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intro c X; simp [Finset.mul_sum, mul_left_comm]

theorem matrixUpperWeight_lie (μ : Fin n → ℂ) (X Y : matrixUpperLie n) :
    matrixUpperWeight n μ ⁅X, Y⁆ = 0 := by
  change (∑ i, μ i * ((⁅X, Y⁆ : matrixUpperLie n) : M) i i) = 0
  apply Finset.sum_eq_zero
  intro i _
  change μ i * ((X.val * Y.val) i i - (Y.val * X.val) i i) = 0
  rw [matrixUpper_mul_diagonal, matrixUpper_mul_diagonal, mul_comm (X.val i i), sub_self, mul_zero]

def matrixUpperScalarAction (μ : Fin n → ℂ) :
    matrixUpperLie n →ₗ⁅ℂ⁆ Module.End ℂ ℂ where
  toFun X := matrixUpperWeight n μ X • LinearMap.id
  map_add' := by intro X Y; simp only [map_add, add_smul]
  map_smul' := by intro c X; simp only [map_smul, smul_assoc, RingHom.id_apply]
  map_lie' := by
    intro X Y
    rw [matrixUpperWeight_lie, zero_smul]
    ext z
    simp [Ring.lie_def, smul_smul, mul_comm]

def matrixDiagonalCoordinates : matrixDiagonalLie n ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun X := X.val.diag
  invFun := matrixDiagonalParameter n
  left_inv X := Subtype.ext (Matrix.IsDiag.diagonal_diag X.property)
  right_inv a := Matrix.diag_diagonal a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixRowWeight (μ : Fin n → ℂ) : Module.Dual ℂ (matrixDiagonalLie n) :=
  (matrixUpperWeight n μ).comp ((matrixDiagonalLie n).inclusion
    (matrixDiagonal_le_upper n)).toLinearMap

theorem matrixUpperScalarAction_diagonal (μ : Fin n → ℂ) (H : matrixDiagonalLie n) :
    matrixUpperScalarAction n μ ((matrixDiagonalLie n).inclusion
      (matrixDiagonal_le_upper n) H) 1 = matrixRowWeight n μ H := by
  change (matrixUpperWeight n μ _) * 1 = _
  exact mul_one _

/-- The indices of the negative coordinate roots. -/
abbrev MatrixLowerIndex := {p : Fin n × Fin n // p.2 < p.1}

def matrixLowerCoordinates : matrixLowerStrictLie n ≃ₗ[ℂ] (MatrixLowerIndex n → ℂ) where
  toFun X p := X.val p.val.1 p.val.2
  invFun f := ⟨fun i j ↦ if h : j < i then f ⟨(i, j), h⟩ else 0, by
    intro i j hij
    exact dif_neg (not_lt_of_ge hij)⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change (if _ : j < i then X.val i j else 0) = X.val i j
    split_ifs with h
    · rfl
    · exact (X.property i j (le_of_not_gt h)).symm
  right_inv f := by
    funext p
    exact dif_pos p.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixLowerBasis : Module.Basis (MatrixLowerIndex n) ℂ (matrixLowerStrictLie n) :=
  (Pi.basisFun ℂ (MatrixLowerIndex n)).map (matrixLowerCoordinates n).symm

theorem matrixLowerBasis_entry (p : MatrixLowerIndex n) (i j : Fin n) :
    ((matrixLowerBasis n p : matrixLowerStrictLie n) : M) i j =
      if h : j < i then if (⟨(i, j), h⟩ : MatrixLowerIndex n) = p then 1 else 0 else 0 := by
  rw [matrixLowerBasis, Module.Basis.map_apply]
  change (if h : j < i then (Pi.basisFun ℂ (MatrixLowerIndex n) p) ⟨(i, j), h⟩ else 0) = _
  simp only [Pi.basisFun_apply, Pi.single_apply]

theorem matrixLowerBasis_single (p : MatrixLowerIndex n) :
    ((matrixLowerBasis n p : matrixLowerStrictLie n) : M) =
      Matrix.single p.val.1 p.val.2 1 := by
  ext i j
  rw [matrixLowerBasis_entry, Matrix.single_apply]
  by_cases h : j < i
  · have he : (⟨(i, j), h⟩ : MatrixLowerIndex n) = p ↔ p.val.1 = i ∧ p.val.2 = j := by
      constructor
      · intro he
        rw [← he]
        exact ⟨rfl, rfl⟩
      · rintro ⟨hi, hj⟩
        exact Subtype.ext (Prod.ext hi.symm hj.symm)
    simp only [dif_pos h, he]
  · have hp : ¬(p.val.1 = i ∧ p.val.2 = j) := by
      rintro ⟨rfl, rfl⟩
      exact h p.property
    simp only [dif_neg h, if_neg hp]

def matrixLowerWeight (p : MatrixLowerIndex n) : Module.Dual ℂ (matrixDiagonalLie n) where
  toFun H := H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2
  map_add' := by
    intro H K
    change (H.val p.val.1 p.val.1 + K.val p.val.1 p.val.1) -
        (H.val p.val.2 p.val.2 + K.val p.val.2 p.val.2) =
      (H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2) +
        (K.val p.val.1 p.val.1 - K.val p.val.2 p.val.2)
    ring
  map_smul' := by
    intro c H
    change c * H.val p.val.1 p.val.1 - c * H.val p.val.2 p.val.2 =
      c * (H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2)
    ring

theorem matrixLowerBasis_weight (p : MatrixLowerIndex n) (H : matrixDiagonalLie n) :
    ⁅(H : M), (matrixLowerBasis n p : M)⁆ =
      matrixLowerWeight n p H • (matrixLowerBasis n p : M) := by
  rw [matrixLowerBasis_single]
  let a := H.val.diag
  have hH : H.val = Matrix.diagonal a := H.property.diagonal_diag.symm
  rw [hH]
  ext i j
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.single_apply]
  split_ifs with hi
  · rcases hi with ⟨rfl, rfl⟩
    simp only [mul_one, one_mul]
    rfl
  all_goals simp

/-- Strictly lower and upper triangular matrices give the required
complementary vector subspaces for the PBW theorem. -/
theorem matrix_triangular_isCompl :
    IsCompl (matrixLowerStrictLie n).toSubmodule (matrixUpperLie n).toSubmodule := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro X hL hU
    ext i j
    rcases le_or_gt i j with h | h
    · exact hL i j h
    · exact hU i j h
  · apply codisjoint_iff.mpr
    apply top_unique
    intro X _
    let L : M := fun i j ↦ if j < i then X i j else 0
    let U : M := fun i j ↦ if j < i then 0 else X i j
    apply Submodule.mem_sup.mpr
    refine ⟨L, ?_, U, ?_, ?_⟩
    · intro i j hij
      simp only [L, if_neg (not_lt_of_ge hij)]
    · intro i j hij
      simp only [U, if_pos hij]
    · ext i j
      change (if j < i then X i j else 0) + (if j < i then 0 else X i j) = X i j
      split_ifs <;> simp

local instance : LinearOrder (MatrixLowerIndex n) :=
  LinearOrder.lift' (fun p : MatrixLowerIndex n ↦ finProdFinEquiv p.val)
    (finProdFinEquiv.injective.comp Subtype.val_injective)

abbrev matrixVerma (μ : Fin n → ℂ) :=
  compactLieInducedModule (matrixUpperLie n) (matrixUpperScalarAction n μ)

/-- PBW words in the actual negative matrix units span every quotient
of the general linear Verma module and retain their diagonal weights. -/
theorem matrixVerma_quotient_weight_words (μ : Fin n → ℂ)
    (N : Submodule (UniversalEnvelopingAlgebra ℂ M) (matrixVerma n μ)) :
    let v := N.mkQ (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ) 1)
    let word (xs : List (MatrixLowerIndex n)) :=
      pbwMonomial ℂ M (fun p ↦ (matrixLowerBasis n p : M)) xs • v
    Submodule.span ℂ (Set.range word) = ⊤ ∧
      ∀ xs (H : matrixDiagonalLie n), UniversalEnvelopingAlgebra.ι ℂ (H : M) • word xs =
        (matrixRowWeight n μ H + (xs.map fun p ↦ matrixLowerWeight n p H).sum) • word xs := by
  exact span_lieInduced_quotient_root_words (matrixDiagonalLie n) (matrixUpperLie n)
    (matrixDiagonal_le_upper n) (matrixUpperScalarAction n μ) (matrixRowWeight n μ)
    (matrixUpperScalarAction_diagonal n μ) (matrixLowerStrictLie n).toSubmodule
    (matrix_triangular_isCompl n) (matrixLowerBasis n) (Module.finBasis ℂ (matrixUpperLie n))
    (matrixLowerWeight n) (matrixLowerBasis_weight n) N

end ClassicalFPP.SectionFour
