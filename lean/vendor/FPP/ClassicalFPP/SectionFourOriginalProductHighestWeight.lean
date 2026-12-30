import ClassicalFPP.SectionFourOriginalMatrixHighest
import ClassicalFPP.SectionFourOriginalNativeCompact
import ClassicalFPP.SectionFourOriginalBottomCartan
import ClassicalFPP.SectionFourContentLeviProductLie
import ClassicalFPP.ProductRationalTensorDifferential
import ClassicalFPP.SectionFourLocalShiftedSites

/-! Actual compact Cartan and positive-root matrices used in the
highest-weight comparison for an original signed-content factor. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct Classical ComplexConjugate

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem linear_map_matrix_scalar_left
    {I J K S : Type*} [Fintype J] [CommRing S] [Algebra ℂ S]
    (f : S →ₗ[ℂ] ℂ) (A : Matrix I J ℂ) (M : Matrix J K S) :
    ((A.map (algebraMap ℂ S)) * M).map f = A * M.map f := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change f ((algebraMap ℂ S) (A i j) * M j k) = A i j * f (M j k)
  rw [← Algebra.smul_def, map_smul]
  rfl

private theorem linear_map_matrix_scalar_right
    {I J K S : Type*} [Fintype J] [CommRing S] [Algebra ℂ S]
    (f : S →ₗ[ℂ] ℂ) (M : Matrix I J S) (A : Matrix J K ℂ) :
    (M * A.map (algebraMap ℂ S)).map f = M.map f * A := by
  ext i k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change f (M i j * (algebraMap ℂ S) (A j k)) = f (M i j) * A j k
  rw [mul_comm (M i j), ← Algebra.smul_def, map_smul]
  exact mul_comm _ _

/-- The fixed symplectic change of basis commutes with every complex
linear coefficient functional, in particular with actual tangent functionals. -/
theorem scalarSymplecticCayley_map_linear
    {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
    (f : S →ₗ[ℂ] ℂ) (M : Matrix (I ⊕ I) (I ⊕ I) S) :
    (scalarSymplecticCayley M).map f =
      symplecticCayleyInverse I * M.map f * symplecticCayleyMatrix I := by
  change (((symplecticCayleyInverse I).map (algebraMap ℂ S)) * M *
    (symplecticCayleyMatrix I).map (algebraMap ℂ S)).map f = _
  rw [linear_map_matrix_scalar_right, linear_map_matrix_scalar_left]

/-- The defining upper block of the fixed symplectic change of basis
depends on the four corresponding original blocks by this linear formula. -/
theorem scalarSymplecticCayley_upper_formula
    {I S : Type*} [Fintype I] [LinearOrder I] [CommRing S] [Algebra ℂ S]
    (M : Matrix (I ⊕ I) (I ⊕ I) S) :
    (scalarSymplecticCayley M).toBlocks₁₁ =
      (1 / 2 : ℂ) • M.toBlocks₁₁ + (Complex.I / 2 : ℂ) • M.toBlocks₂₁ -
        (Complex.I / 2 : ℂ) • M.toBlocks₁₂ + (1 / 2 : ℂ) • M.toBlocks₂₂ := by
  have hR : scalarSymplecticCayleyInverse I S =
      Matrix.fromBlocks ((1 / 2 : ℂ) • (1 : Matrix I I S))
        ((Complex.I / 2 : ℂ) • (1 : Matrix I I S))
        (Complex.I • (1 : Matrix I I S)) 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [scalarSymplecticCayleyInverse, symplecticCayleyInverse,
        Matrix.fromBlocks, Matrix.one_apply, hij, Algebra.smul_def,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_def]
  have hQ : scalarSymplecticCayleyMatrix I S =
      Matrix.fromBlocks (1 : Matrix I I S) ((-Complex.I / 2 : ℂ) • (1 : Matrix I I S))
        (-Complex.I • (1 : Matrix I I S)) ((1 / 2 : ℂ) • (1 : Matrix I I S)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [scalarSymplecticCayleyMatrix, symplecticCayleyMatrix,
        Matrix.fromBlocks, Matrix.one_apply, hij, Algebra.smul_def,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_def]
  rw [scalarSymplecticCayley_apply, hR, hQ, ← Matrix.fromBlocks_toBlocks M]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    add_smul, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

/-- At the identity, differentiating the inverse of an actual matrix
unit negates its differential. -/
theorem tangent_matrix_unit_inverse
    {I B : Type*} [Fintype I] [DecidableEq I] [CommRing B] [HopfAlgebra ℂ B]
    (Y : AlgebraicGroupLieAlgebra ℂ B) (U : Matrix.GeneralLinearGroup I B)
    (hU : U.val.map (Coalgebra.counit (R := ℂ)) = 1) :
    (U⁻¹).val.map (tangentFunctional B Y) = -U.val.map (tangentFunctional B Y) := by
  have hUi : (U⁻¹).val.map (Coalgebra.counit (R := ℂ)) = 1 := by
    have h := congrArg (fun M : Matrix I I B ↦ M.map (Bialgebra.counitAlgHom ℂ B)) U.mul_inv
    rw [Matrix.map_mul, show (1 : Matrix I I B).map (Bialgebra.counitAlgHom ℂ B) = 1 by
      exact Matrix.map_one _ (map_zero _) (map_one _)] at h
    change U.val.map (Coalgebra.counit (R := ℂ)) *
      (U⁻¹).val.map (Coalgebra.counit (R := ℂ)) = 1 at h
    simpa only [hU, Matrix.one_mul] using h
  have h := congrArg (fun M : Matrix I I B ↦ M.map (tangentFunctional B Y)) U.mul_inv
  have hm : (U.val * (U⁻¹).val).map (tangentFunctional B Y) =
      U.val.map (tangentFunctional B Y) * (U⁻¹).val.map (Coalgebra.counit (R := ℂ)) +
        U.val.map (Coalgebra.counit (R := ℂ)) * (U⁻¹).val.map (tangentFunctional B Y) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, tangentFunctional_mul,
      Matrix.add_apply, Finset.sum_add_distrib]
  rw [hm, hU, hUi, Matrix.mul_one, Matrix.one_mul] at h
  have hzero : (1 : Matrix I I B).map (tangentFunctional B Y) = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, tangentFunctional]
  rw [hzero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "K" => (P).k
local notation "𝔱" => originalNativeCompactCartan n
local notation "F" => originalNativeCompactLieEquiv n
local notation "D" => originalNativeCompactWeightData n

/-- The actual tangent matrix in the original native phase convention. -/
def originalLeviNativeTangentMatrix (c : Fin n → ℝ)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)) :
    Matrix (Fin n) (Fin n) ℂ :=
  -((compactLeviUniversalGeneralLinear n c).val.map
    (tangentFunctional (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) Y)).transpose

/-- The tangent inclusion differentiates the original defining coefficients. -/
theorem originalCompactLeviAmbient_inclusion_matrix (c : Fin n → ℝ)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)) :
    (symplecticComplexification ((originalCompactLeviAmbientPair n c).inclusion Y)).val =
      (compactLeviComplexDefiningMatrix n c).map
        (tangentFunctional (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) Y) := by
  let Y₀ := coordinateTangentMap (compactLeviComplexRestriction n c) Y
  change (symplecticComplexification (symplecticComplexification.symm
    (compactDefiningSymplecticLieHom n Y₀))).val = _
  rw [LieEquiv.apply_symm_apply]
  change compactDefiningMatrixLieHom n Y₀ = _
  rw [compactDefiningMatrixLieHom_apply, compactLeviComplexDefiningMatrix_restriction]
  ext i j
  change tangentFunctional _ Y₀
    (rationalDefiningCoefficientMatrix (compactSymplecticDefiningRepresentation n) i j) = _
  rw [compactSymplecticDefiningRepresentation_coefficients]
  exact LinearMap.congr_fun (coordinateTangentMap_functional (compactLeviComplexRestriction n c) Y)
    (compactComplexDefiningMatrix n i j)

/-- The actual coefficient tangent is the native compact Lie matrix,
with the prescribed sign and transpose rather than merely its diagonal entries. -/
theorem originalLeviNativeTangentMatrix_of_compact
    (c : Fin n → ℝ)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
    (Z : K) (hZ : (originalCompactLeviAmbientPair n c).inclusion Y = Z.val) :
    originalLeviNativeTangentMatrix n c Y = (F) Z := by
  have hm := originalCompactLeviAmbient_inclusion_matrix n c Y
  rw [hZ] at hm
  have hn := congrArg (fun X : LieAlgebra.Symplectic.sp (Fin n) ℂ ↦ X.val.toBlocks₁₁)
    (originalNativeCompactLieEquiv_coordinates n Z)
  change (symplecticPhaseLieEquiv (symplecticCayley (symplecticComplexification Z.val))).val.toBlocks₁₁ =
    (F) Z at hn
  rw [symplecticPhaseLieEquiv_apply, symplecticCayley_apply] at hn
  unfold originalLeviNativeTangentMatrix
  rw [compactLeviUniversalGeneralLinear_matrix]
  change -((scalarSymplecticCayley (compactLeviComplexDefiningMatrix n c)).map
    (tangentFunctional (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) Y)).toBlocks₁₁.transpose = _
  rw [scalarSymplecticCayley_map_linear, ← hm]
  exact hn

/-- The actual defining general-linear block is the identity at the counit. -/
theorem compactLeviUniversalGeneralLinear_counit (c : Fin n → ℝ) :
    (compactLeviUniversalGeneralLinear n c).val.map (Coalgebra.counit (R := ℂ)) = 1 := by
  rw [← compactLeviGeneralLinearRestriction_matrix n c]
  ext i j
  change Coalgebra.counit (R := ℂ)
    (compactLeviGeneralLinearRestriction n c (TauCeti.GeneralLinear.genericMatrix ℂ n i j)) = _
  rw [CoalgHomClass.counit_comp_apply]
  exact congrFun (congrFun (TauCeti.GeneralLinear.map_counit_genericMatrix ℂ n) i) j

/-- Both original unitary compact tangent blocks are computed on the
full native matrix: the positive block is unchanged and the negative
block is its negative transpose. -/
theorem originalNativeUnitaryCompactCoordinates_tangent_blocks
    (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (Y : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a)) :
    (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) Y
      ((originalNativeUnitaryCompactCoordinates p q a ha).topEntry i j)) =
      (fun i j ↦ originalLeviNativeTangentMatrix (p + q) (compactFactorSignedLevel p q a) Y
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) ∧
    (fun i j ↦ tangentFunctional (ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a) Y
      ((originalNativeUnitaryCompactCoordinates p q a ha).bottomEntry i j)) =
      (fun i j ↦ -originalLeviNativeTangentMatrix (p + q) (compactFactorSignedLevel p q a) Y
        (finSumFinEquiv (Sum.inr j)) (finSumFinEquiv (Sum.inr i))) := by
  let U := compactFactorTopGeneralLinear p q a ha
  have hU : U.val.map (Coalgebra.counit (R := ℂ)) = 1 := by
    ext i j
    change Coalgebra.counit (R := ℂ)
      ((compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val
        (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) = _
    have h := congrFun (congrFun (compactLeviUniversalGeneralLinear_counit (p + q)
      (compactFactorSignedLevel p q a)) (finSumFinEquiv (Sum.inl i)))
        (finSumFinEquiv (Sum.inl j))
    simpa only [Matrix.map_apply, Matrix.one_apply, finSumFinEquiv.injective.eq_iff,
      Sum.inl.injEq] using h
  constructor
  · ext i j
    rw [originalNativeUnitaryCompactCoordinates_top]
    exact congrFun (congrFun (tangent_matrix_unit_inverse Y U hU) j) i
  · ext i j
    rw [originalNativeUnitaryCompactCoordinates_bottom]
    change _ = -(-tangentFunctional _ Y _)
    rw [neg_neg]
    rfl

/-- The actual positive compact root subalgebra has strictly upper
triangular matrices in the original native defining coordinates. -/
theorem originalNativeCompact_positive_matrix_upper (Y : K)
    (hY : Y ∈ positiveRootSubalgebra (𝔱) (D).positiveElement) :
    ∀ i j : Fin n, j ≤ i → (F) Y i j = 0 := by
  intro i j hji
  let f : K →ₗ[ℂ] ℂ :=
    { toFun X := (F) X i j
      map_add' X Z := by simp
      map_smul' z X := by simp }
  have hle : (positiveRootSubalgebra (𝔱) (D).positiveElement).toSubmodule ≤ f.ker := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun η ↦ iSup_le fun hη X hX ↦ ?_
    change (F) X i j = 0
    by_contra hij
    have he := (originalNativeCompact_genWeightSpace_iff n η X).mp hX i j hij
      (originalNativeCompactPositiveElement n)
    have hm : (F) (originalNativeCompactPositiveElement n).val =
        Matrix.diagonal (fun k ↦ -(k.val : ℂ)) :=
      (F).apply_symm_apply _
    rw [hm, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at he
    have hp : (i.val : ℝ) < j.val := by
      change 0 < (η (originalNativeCompactPositiveElement n)).re at hη
      rw [he] at hη
      simpa only [Complex.sub_re, Complex.neg_re, Complex.natCast_re,
        neg_sub_neg, sub_pos] using hη
    exact (not_lt_of_ge hji) (by exact_mod_cast hp)
  exact hle hY

/-- The positive-fibre part of a strictly upper triangular original
matrix remains strictly upper triangular in its actual increasing order. -/
theorem contentPositiveBlock_strictUpper
    (c : Fin n → ℝ) (a : ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, j ≤ i → M i j = 0) :
    ∀ i j : Fin (contentLevelIndexSet c a).card, j ≤ i →
      M (contentLevelIndex c a i) (contentLevelIndex c a j) = 0 := by
  intro i j hji
  exact hM _ _ ((contentLevelIndex c a).monotone hji)

/-- The contragredient negative block, in decreasing original index
order, has the same standard upper-triangular positive system. -/
theorem contentNegativeBlock_strictUpper
    (c : Fin n → ℝ) (a : ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, j ≤ i → M i j = 0) :
    ∀ i j : Fin (contentLevelIndexSet c (-a)).card, j ≤ i →
      -M (contentNegativeLevelIndex c a j) (contentNegativeLevelIndex c a i) = 0 := by
  intro i j hji
  have hi : contentNegativeLevelIndex c a i ≤ contentNegativeLevelIndex c a j :=
    (contentLevelIndex c (-a)).monotone (Fin.rev_le_rev.mpr hji)
  rw [hM _ _ hi, neg_zero]

/-- The two Cartan block matrices use the actual positive and decreasing
negative axes, with the negative Cartan coordinate carrying a minus sign. -/
theorem contentCompactBlocks_diagonal
    (c : Fin n → ℝ) (a : ℝ) (v : Fin n → ℂ) :
    (fun i j : Fin (contentLevelIndexSet c a).card ↦
      (Matrix.diagonal v) (contentLevelIndex c a i) (contentLevelIndex c a j)) =
        Matrix.diagonal (fun i ↦ v (contentLevelIndex c a i)) ∧
    (fun i j : Fin (contentLevelIndexSet c (-a)).card ↦
      -(Matrix.diagonal v) (contentNegativeLevelIndex c a j) (contentNegativeLevelIndex c a i)) =
        Matrix.diagonal (fun i ↦ -v (contentNegativeLevelIndex c a i)) := by
  constructor
  · ext i j
    simp [Matrix.diagonal_apply, (contentLevelIndex c a).injective.eq_iff]
  · have hinj : Function.Injective (contentNegativeLevelIndex c a) := by
      intro i j hij
      apply Fin.rev_injective
      exact (contentLevelIndex c (-a)).injective hij
    ext i j
    simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · have hji : contentNegativeLevelIndex c a j ≠ contentNegativeLevelIndex c a i :=
        fun he ↦ hij (hinj he).symm
      simp [hij, hji]



section ProductMatrices

variable {p q : ℕ} (c₀ : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c₀ ∘ e.symm ∘ Sum.inl
local notation "c₂" => c₀ ∘ e.symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra q (c₂)
local notation "B₀" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c₀
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
variable (φ : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c₀) ≃ₐc[ℂ]
  (ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra p (c₀ ∘ e.symm ∘ Sum.inl) ⊗[ℝ]
    compactLeviCoordinateAlgebra q (c₀ ∘ e.symm ∘ Sum.inr))))

include n c₀ e φ

/-- The two actual compact factor coordinate inclusions after the
specified original product equivalence. -/
def originalCompactProductLeftCoordinate : (ℂ ⊗[ℝ] A₁) →ₐc[ℂ] B₀ :=
  φ.symm.toBialgHom.comp (productCoordinateInl A₁ A₂)

def originalCompactProductRightCoordinate : (ℂ ⊗[ℝ] A₂) →ₐc[ℂ] B₀ :=
  φ.symm.toBialgHom.comp (productCoordinateInr A₁ A₂)

def originalCompactProductMatrixComparison : Prop :=
  compactLeviProductMatrixReindex e Bprod
    ((compactLeviComplexDefiningMatrix n c₀).map φ) =
  Matrix.fromBlocks
    ((compactLeviComplexDefiningMatrix p (c₁)).map (productCoordinateInl A₁ A₂)) 0 0
    ((compactLeviComplexDefiningMatrix q (c₂)).map (productCoordinateInr A₁ A₂))

variable (hφ : originalCompactProductMatrixComparison n c₀ e φ)
include hφ

private theorem product_universal_left (i j : Fin p) :
    φ ((compactLeviUniversalGeneralLinear n c₀).val (e.symm (.inl i)) (e.symm (.inl j))) =
      productCoordinateInl A₁ A₂ ((compactLeviUniversalGeneralLinear p (c₁)).val i j) := by
  let l : Fin p → Fin n := fun i ↦ e.symm (.inl i)
  have hm (i j : Fin p ⊕ Fin p) :
      φ (compactLeviComplexDefiningMatrix n c₀ (Sum.map l l i) (Sum.map l l j)) =
        productCoordinateInl A₁ A₂ (compactLeviComplexDefiningMatrix p (c₁) i j) := by
    have h := congrArg (fun M ↦ M (.inl i) (.inl j)) hφ
    cases i <;> cases j <;> exact h
  rw [compactLeviUniversalGeneralLinear_matrix, compactLeviUniversalGeneralLinear_matrix]
  change φ ((scalarSymplecticCayley (compactLeviComplexDefiningMatrix n c₀)).toBlocks₁₁ (l i) (l j)) = _
  rw [scalarSymplecticCayley_upper_formula, scalarSymplecticCayley_upper_formula]
  change φ.toAlgEquiv.toLinearEquiv.toLinearMap _ =
    (productCoordinateInl A₁ A₂).toAlgHom.toLinearMap _
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, map_add, map_sub, map_smul]
  change (1 / 2 : ℂ) • φ _ + (Complex.I / 2 : ℂ) • φ _ -
    (Complex.I / 2 : ℂ) • φ _ + (1 / 2 : ℂ) • φ _ = _
  simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
    Matrix.submatrix_apply]
  have h11 := hm (.inl i) (.inl j)
  have h21 := hm (.inr i) (.inl j)
  have h12 := hm (.inl i) (.inr j)
  have h22 := hm (.inr i) (.inr j)
  simp only [Sum.map_inl, Sum.map_inr] at h11 h21 h12 h22
  simp only [Matrix.of_apply]
  rw [h11, h21, h12, h22]
  rfl

private theorem product_universal_right (i j : Fin q) :
    φ ((compactLeviUniversalGeneralLinear n c₀).val (e.symm (.inr i)) (e.symm (.inr j))) =
      productCoordinateInr A₁ A₂ ((compactLeviUniversalGeneralLinear q (c₂)).val i j) := by
  let l : Fin q → Fin n := fun i ↦ e.symm (.inr i)
  have hm (i j : Fin q ⊕ Fin q) :
      φ (compactLeviComplexDefiningMatrix n c₀ (Sum.map l l i) (Sum.map l l j)) =
        productCoordinateInr A₁ A₂ (compactLeviComplexDefiningMatrix q (c₂) i j) := by
    have h := congrArg (fun M ↦ M (.inr i) (.inr j)) hφ
    cases i <;> cases j <;> exact h
  rw [compactLeviUniversalGeneralLinear_matrix, compactLeviUniversalGeneralLinear_matrix]
  change φ ((scalarSymplecticCayley (compactLeviComplexDefiningMatrix n c₀)).toBlocks₁₁ (l i) (l j)) = _
  rw [scalarSymplecticCayley_upper_formula, scalarSymplecticCayley_upper_formula]
  change φ.toAlgEquiv.toLinearEquiv.toLinearMap _ =
    (productCoordinateInr A₁ A₂).toAlgHom.toLinearMap _
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, map_add, map_sub, map_smul]
  change (1 / 2 : ℂ) • φ _ + (Complex.I / 2 : ℂ) • φ _ -
    (Complex.I / 2 : ℂ) • φ _ + (1 / 2 : ℂ) • φ _ = _
  simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
    Matrix.submatrix_apply]
  have h11 := hm (.inl i) (.inl j)
  have h21 := hm (.inr i) (.inl j)
  have h12 := hm (.inl i) (.inr j)
  have h22 := hm (.inr i) (.inr j)
  simp only [Sum.map_inl, Sum.map_inr] at h11 h21 h12 h22
  simp only [Matrix.of_apply]
  rw [h11, h21, h12, h22]
  rfl

/-- The complete native tangent matrix on the first actual factor is
the corresponding original matrix submatrix. -/
theorem originalCompactProductLeftCoordinate_nativeTangent
    (Y : AlgebraicGroupLieAlgebra ℂ B₀) :
    originalLeviNativeTangentMatrix p (c₁)
      (coordinateTangentMap (originalCompactProductLeftCoordinate n c₀ e φ) Y) =
        (originalLeviNativeTangentMatrix n c₀ Y).submatrix
          (fun i ↦ e.symm (.inl i)) (fun i ↦ e.symm (.inl i)) := by
  ext i j
  unfold originalLeviNativeTangentMatrix
  change -tangentFunctional _ (coordinateTangentMap (originalCompactProductLeftCoordinate n c₀ e φ) Y)
      ((compactLeviUniversalGeneralLinear p (c₁)).val j i) = _
  rw [coordinateTangentMap_functional]
  have h := congrArg φ.symm (product_universal_left n c₀ e φ hφ j i)
  rw [BialgEquiv.symm_apply_apply] at h
  exact congrArg (fun x : B₀ ↦ -tangentFunctional B₀ Y x) h.symm

/-- The same actual matrix comparison for the entire spectator factor. -/
theorem originalCompactProductRightCoordinate_nativeTangent
    (Y : AlgebraicGroupLieAlgebra ℂ B₀) :
    originalLeviNativeTangentMatrix q (c₂)
      (coordinateTangentMap (originalCompactProductRightCoordinate n c₀ e φ) Y) =
        (originalLeviNativeTangentMatrix n c₀ Y).submatrix
          (fun i ↦ e.symm (.inr i)) (fun i ↦ e.symm (.inr i)) := by
  ext i j
  unfold originalLeviNativeTangentMatrix
  change -tangentFunctional _ (coordinateTangentMap (originalCompactProductRightCoordinate n c₀ e φ) Y)
      ((compactLeviUniversalGeneralLinear q (c₂)).val j i) = _
  rw [coordinateTangentMap_functional]
  have h := congrArg φ.symm (product_universal_right n c₀ e φ hφ j i)
  rw [BialgEquiv.symm_apply_apply] at h
  exact congrArg (fun x : B₀ ↦ -tangentFunctional B₀ Y x) h.symm

end ProductMatrices

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (originalContentParabolic n μ hμ hc))

/-- The actual Cartan tangent has the full prescribed native diagonal
matrix, including every original axis. -/
theorem originalContentCartan_nativeTangent_diagonal (T : (D).h) :
    originalLeviNativeTangentMatrix n c (C.tangent T) =
      Matrix.diagonal (originalNativeCompactCartanCoordinates n T) := by
  have h := originalLeviNativeTangentMatrix_of_compact n c (C.tangent T) T.val
    (C.tangent_eq T)
  exact h.trans (Matrix.IsDiag.diagonal_diag T.property).symm

/-- Every positive compact tangent required in the original Levi
highest-weight definition has a strictly upper triangular native matrix. -/
theorem originalContentCartan_nativeTangent_positive
    (Y : AlgebraicGroupLieAlgebra ℂ B)
    (hY : (Q).ambientPair.inclusion Y ∈
      (positiveRootSubalgebra (D).h (D).positiveElement).map (P).k.incl) :
    ∀ i j : Fin n, j ≤ i → originalLeviNativeTangentMatrix n c Y i j = 0 := by
  obtain ⟨Z, hZ, he⟩ := hY
  rw [originalLeviNativeTangentMatrix_of_compact n c Y Z he.symm]
  exact originalNativeCompact_positive_matrix_upper n Z hZ

/-- Standard matrix highest-vector equations imply the actual original
Levi highest-weight condition, with the identical nonzero vector. -/
theorem originalContentCartan_highest_of_native_matrix
    (τ : LeviCompactType B) (ξ : C.Weight) (v : Fin τ.dim → ℂ) (hv : v ≠ 0)
    (hdiag : ∀ (Y : AlgebraicGroupLieAlgebra ℂ B) (a : Fin n → ℂ),
      originalLeviNativeTangentMatrix n c Y = Matrix.diagonal a →
        (letI := τ.action; RationalComodule.lieAction (Fin τ.dim → ℂ)) Y v =
          (∑ i, originalNativeCompactWeightCoordinates n ξ i * a i) • v)
    (hupper : ∀ Y : AlgebraicGroupLieAlgebra ℂ B,
      (∀ i j : Fin n, j ≤ i → originalLeviNativeTangentMatrix n c Y i j = 0) →
        (letI := τ.action; RationalComodule.lieAction (Fin τ.dim → ℂ)) Y v = 0) :
    C.IsLeviHighestWeight τ ξ := by
  letI := τ.action
  refine ⟨v, hv, ?_, ?_⟩
  · intro T
    have ht := hdiag (C.tangent T) (originalNativeCompactCartanCoordinates n T)
      (originalContentCartan_nativeTangent_diagonal n μ hμ hc C T)
    rw [← originalNativeCompactWeight_eval_coordinates n ξ T] at ht
    exact ht
  · intro Y hY
    exact hupper Y (originalContentCartan_nativeTangent_positive n μ hμ hc Y hY)

end ClassicalFPP.SectionFour
