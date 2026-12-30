import ClassicalFPP.SectionFourUnitaryCompactEvaluation
import ClassicalFPP.SectionFourUnitaryCurveCharacters
import Mathlib.LinearAlgebra.Matrix.Block

/-! The same unitary compact highest vector for group characters and Lie tangents. -/

noncomputable section
open Matrix TauCeti.GeneralLinear WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators ContDiff Manifold Matrix.Norms.Operator

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

def compactDiagonalCurve {n : ℕ} (x : Fin n → ℂ) (t : ℝ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * x i)))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Complex.exp_ne_zero _))

theorem compactDiagonalCurve_zero {n : ℕ} (x : Fin n → ℂ) : compactDiagonalCurve x 0 = 1 := by
  apply Units.ext
  simp [compactDiagonalCurve, Matrix.diagonal_one]

theorem compactDiagonalCurve_smooth {n : ℕ} (x : Fin n → ℂ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (compactDiagonalCurve x) := by
  apply ContMDiff.of_comp_isOpenEmbedding (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ))
    (f := compactDiagonalCurve x) (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℂ))
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
    (fun t : ℝ ↦ Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * x i)))
  rw [contMDiff_iff_contDiff]
  have hr : ContDiff ℝ ∞ (fun t : ℝ ↦ fun i : Fin n ↦ Complex.exp ((t : ℂ) * x i)) := by
    apply contDiff_pi.mpr
    intro i
    exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact ((Matrix.diagonalLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hr

theorem compactDiagonalCurve_entry_derivative {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (compactDiagonalCurve x t).val i j)
      (Matrix.diagonal x i j) 0 := by
  change HasDerivAt (fun t : ℝ ↦ Matrix.diagonal (fun k ↦ Complex.exp ((t : ℂ) * x k)) i j)
    (Matrix.diagonal x i j) 0
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    have h := (Complex.hasDerivAt_exp ((0 : ℂ) * x i)).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).mul_const (x i))
    simpa only [zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_zero,
      Function.comp_def, id_eq] using h.comp_ofReal
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact hasDerivAt_const 0 0

private theorem compactUpperCurve_det {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) (t : ℝ) :
    (1 + (t : ℂ) • X).det = 1 := by
  have ht : (1 + (t : ℂ) • X).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    rw [if_neg (ne_of_gt hji), hX i j (not_lt.mpr hji.le), mul_zero, zero_add]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [Matrix.add_apply, Matrix.smul_apply, hX _ _ (lt_irrefl _)]

def compactUpperCurve {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) (t : ℝ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + (t : ℂ) • X)
    (by rw [compactUpperCurve_det X hX t]; exact one_ne_zero)

theorem compactUpperCurve_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) : compactUpperCurve X hX 0 = 1 := by
  apply Units.ext
  simp [compactUpperCurve]

theorem compactUpperCurve_smooth {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (compactUpperCurve X hX) := by
  apply ContMDiff.of_comp_isOpenEmbedding (I := 𝓘(ℝ, ℝ))
    (I' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ))
    (f := compactUpperCurve X hX) (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) ℂ))
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
    (fun t : ℝ ↦ 1 + (t : ℂ) • X)
  rw [contMDiff_iff_contDiff]
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.smul contDiff_const)

theorem compactUpperCurve_entry_derivative {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (compactUpperCurve X hX t).val i j) (X i j) 0 := by
  change HasDerivAt (fun t : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j + (t : ℂ) * X i j)
    (X i j) 0
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const (X i j)).const_add
    ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
  simpa only [Complex.ofReal_zero, Function.comp_def, id_eq, one_mul] using h.comp_ofReal

theorem compactUpperCurve_unipotent {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) (t : ℝ) :
    UnitaryCompactCoordinates.IsUpperUnipotent (compactUpperCurve X hX t) := by
  constructor
  · intro i
    change (1 : Matrix (Fin n) (Fin n) ℂ) i i + (t : ℂ) * X i i = 1
    simp [hX i i (lt_irrefl i)]
  · intro i j hji
    change (1 : Matrix (Fin n) (Fin n) ℂ) i j + (t : ℂ) * X i j = 0
    simp [Matrix.one_apply_ne (ne_of_gt hji), hX i j (not_lt.mpr hji.le)]

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] {p q : ℕ}
  (C : UnitaryCompactCoordinates A₀ p q)

/-- A group highest-weight vector is an infinitesimal highest-weight
vector on the identical vector space. Diagonal tangents act by the
prescribed weight, and strictly upper-triangular tangents annihilate it. -/
theorem unitaryCompact_highestVector_differential
    (τ : CompactType A₀) (μ : UnitaryWeight p q) (h : C.HasHighestWeight τ μ) :
    ∃ v : Fin τ.dim → ℂ, v ≠ 0 ∧
      (∀ D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀),
        (∀ i j, i ≠ j → tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.topEntry i j) = 0) →
        (∀ i j, i ≠ j → tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.bottomEntry i j) = 0) →
        LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A₀) D) (τ.action.coact v) =
          ((∑ i, (μ.top i : ℂ) * tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.topEntry i i)) +
            ∑ j, (μ.bottom j : ℂ) * tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.bottomEntry j j)) • v) ∧
      (∀ D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀),
        (∀ i j, ¬ i < j → tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.topEntry i j) = 0) →
        (∀ i j, ¬ i < j → tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.bottomEntry i j) = 0) →
        LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A₀) D) (τ.action.coact v) = 0) := by
  obtain ⟨a, b, ha, hb, v, hv, hdiag, hupper⟩ := h
  refine ⟨v, hv, ?_, ?_⟩
  · intro D ht hs
    let x : Fin p → ℂ := fun i ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.topEntry i i)
    let y : Fin q → ℂ := fun j ↦ tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.bottomEntry j j)
    let ε : ℝ → (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ := fun t ↦
      unitaryCompactMatrixPoint C (compactDiagonalCurve x t, compactDiagonalCurve y t)
    have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
      unitaryCompactMatrixPoint_curve_differentiable C _ _
        (compactDiagonalCurve_smooth x) (compactDiagonalCurve_smooth y)
    have h0 : ε 0 = (1 : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)).ofConv := by
      dsimp only [ε]
      rw [compactDiagonalCurve_zero, compactDiagonalCurve_zero, unitaryCompactMatrixPoint_one]
    have he : coordinateCurveTangent ε hd h0 = D := by
      apply unitaryCompact_tangent_ext C
      · intro i j
        have he := coordinateCurveTangent_hasDerivAt ε hd h0 (C.topEntry i j)
        have he' : HasDerivAt (fun t : ℝ ↦ (compactDiagonalCurve x t).val i j)
            (tangentFunctional (ℂ ⊗[ℝ] A₀) (coordinateCurveTangent ε hd h0) (C.topEntry i j)) 0 := by
          simpa only [ε, unitaryCompactMatrixPoint_top] using he
        rw [he'.unique (compactDiagonalCurve_entry_derivative x i j)]
        by_cases hij : i = j
        · subst j
          exact Matrix.diagonal_apply_eq x i
        · simp only [Matrix.diagonal_apply_ne _ hij, ht i j hij]
      · intro i j
        have he := coordinateCurveTangent_hasDerivAt ε hd h0 (C.bottomEntry i j)
        have he' : HasDerivAt (fun t : ℝ ↦ (compactDiagonalCurve y t).val i j)
            (tangentFunctional (ℂ ⊗[ℝ] A₀) (coordinateCurveTangent ε hd h0) (C.bottomEntry i j)) 0 := by
          simpa only [ε, unitaryCompactMatrixPoint_bottom] using he
        rw [he'.unique (compactDiagonalCurve_entry_derivative y i j)]
        by_cases hij : i = j
        · subst j
          exact Matrix.diagonal_apply_eq y i
        · simp only [Matrix.diagonal_apply_ne _ hij, hs i j hij]
    have horbit (t : ℝ) : atPoint (ε t) τ.action v =
        ((∏ i, Complex.exp ((t : ℂ) * x i) ^ a i) *
          ∏ j, Complex.exp ((t : ℂ) * y j) ^ b j) • v := by
      apply hdiag (toConv (ε t))
        (fun i ↦ Units.mk0 (Complex.exp ((t : ℂ) * x i)) (Complex.exp_ne_zero _))
        (fun j ↦ Units.mk0 (Complex.exp ((t : ℂ) * y j)) (Complex.exp_ne_zero _))
      · rw [show C.points (toConv (ε t)) = (compactDiagonalCurve x t, compactDiagonalCurve y t)
          from unitaryCompactMatrixPoint_points C _]
        rfl
      · rw [show C.points (toConv (ε t)) = (compactDiagonalCurve x t, compactDiagonalCurve y t)
          from unitaryCompactMatrixPoint_points C _]
        rfl
    have hscalar := coordinateCurve_coaction_scalar ε hd h0 τ.action v _ _
      (hasDerivAt_unitaryDiagonalCharacter a b x y) horbit
    rw [he] at hscalar
    have hac (i : Fin p) : (μ.top i : ℂ) = (a i : ℂ) := by exact_mod_cast ha i
    have hbc (j : Fin q) : (μ.bottom j : ℂ) = (b j : ℂ) := by exact_mod_cast hb j
    simpa only [hac, hbc, x, y] using hscalar
  · intro D ht hs
    let X : Matrix (Fin p) (Fin p) ℂ := fun i j ↦
      tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.topEntry i j)
    let Y : Matrix (Fin q) (Fin q) ℂ := fun i j ↦
      tangentFunctional (ℂ ⊗[ℝ] A₀) D (C.bottomEntry i j)
    let ε : ℝ → (ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ := fun t ↦
      unitaryCompactMatrixPoint C (compactUpperCurve X ht t, compactUpperCurve Y hs t)
    have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
      unitaryCompactMatrixPoint_curve_differentiable C _ _
        (compactUpperCurve_smooth X ht) (compactUpperCurve_smooth Y hs)
    have h0 : ε 0 = (1 : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)).ofConv := by
      dsimp only [ε]
      rw [compactUpperCurve_zero, compactUpperCurve_zero, unitaryCompactMatrixPoint_one]
    have he : coordinateCurveTangent ε hd h0 = D := by
      apply unitaryCompact_tangent_ext C
      · intro i j
        have he := coordinateCurveTangent_hasDerivAt ε hd h0 (C.topEntry i j)
        have he' : HasDerivAt (fun t : ℝ ↦ (compactUpperCurve X ht t).val i j)
            (tangentFunctional (ℂ ⊗[ℝ] A₀) (coordinateCurveTangent ε hd h0) (C.topEntry i j)) 0 := by
          simpa only [ε, unitaryCompactMatrixPoint_top] using he
        exact he'.unique (compactUpperCurve_entry_derivative X ht i j)
      · intro i j
        have he := coordinateCurveTangent_hasDerivAt ε hd h0 (C.bottomEntry i j)
        have he' : HasDerivAt (fun t : ℝ ↦ (compactUpperCurve Y hs t).val i j)
            (tangentFunctional (ℂ ⊗[ℝ] A₀) (coordinateCurveTangent ε hd h0) (C.bottomEntry i j)) 0 := by
          simpa only [ε, unitaryCompactMatrixPoint_bottom] using he
        exact he'.unique (compactUpperCurve_entry_derivative Y hs i j)
    have horbit (t : ℝ) : atPoint (ε t) τ.action v = (1 : ℂ) • v := by
      rw [one_smul]
      apply hupper (toConv (ε t))
      · rw [show C.points (toConv (ε t)) = (compactUpperCurve X ht t, compactUpperCurve Y hs t)
          from unitaryCompactMatrixPoint_points C _]
        exact compactUpperCurve_unipotent X ht t
      · rw [show C.points (toConv (ε t)) = (compactUpperCurve X ht t, compactUpperCurve Y hs t)
          from unitaryCompactMatrixPoint_points C _]
        exact compactUpperCurve_unipotent Y hs t
    have hscalar := coordinateCurve_coaction_scalar ε hd h0 τ.action v (fun _ ↦ 1) 0
      (hasDerivAt_const 0 1) horbit
    rw [he, zero_smul] at hscalar
    exact hscalar

end ClassicalFPP.SectionFour
