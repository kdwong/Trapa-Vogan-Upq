import ClassicalFPP.SectionSixUnitaryCentralizer

/-! Positive weighted rotations and their unitary centralizers. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "C[" ι "]" => Matrix ι ι ℂ
local notation "M[" ι "]" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

def weightedRotation (c : I → ℝ) : M[I] :=
  Matrix.fromBlocks 0 (-Matrix.diagonal c) (Matrix.diagonal c) 0

def complexRotationDiagonal (c : I → ℝ) : C[I] :=
  Matrix.diagonal (fun i ↦ (c i : ℂ))

theorem commute_weightedRotation_implies_commute_J (c : I → ℝ)
    (hc : ∀ i, 0 < c i) (M : M[I]) (hM : Commute M (weightedRotation c)) :
    Commute M (Matrix.J I ℝ) := by
  have he : Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ *
      Matrix.fromBlocks 0 (-Matrix.diagonal c) (Matrix.diagonal c) 0 =
      Matrix.fromBlocks 0 (-Matrix.diagonal c) (Matrix.diagonal c) 0 *
        Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    rw [Matrix.fromBlocks_toBlocks]
    exact hM.eq
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at he
  have h₁ := congrArg Matrix.toBlocks₁₁ he
  have h₂ := congrArg Matrix.toBlocks₁₂ he
  have h₃ := congrArg Matrix.toBlocks₂₁ he
  have h₄ := congrArg Matrix.toBlocks₂₂ he
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg] at h₁ h₂ h₃ h₄
  have hB : M.toBlocks₁₂ = -M.toBlocks₂₁ := by
    ext i j
    have h₁' := congrFun (congrFun h₁ i) j
    have h₄' := congrFun (congrFun h₄ i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at h₁' h₄'
    have hzero : (c i + c j) * (M.toBlocks₁₂ i j + M.toBlocks₂₁ i j) = 0 := by
      nlinarith [h₁', h₄']
    have hs : c i + c j ≠ 0 := ne_of_gt (add_pos (hc i) (hc j))
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left hs)
  have hE : M.toBlocks₂₂ = M.toBlocks₁₁ := by
    ext i j
    have h₂' := congrFun (congrFun h₂ i) j
    have h₃' := congrFun (congrFun h₃ i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at h₂' h₃'
    have hzero : (c i + c j) * (M.toBlocks₂₂ i j - M.toBlocks₁₁ i j) = 0 := by
      nlinarith [h₂', h₃']
    have hs : c i + c j ≠ 0 := ne_of_gt (add_pos (hc i) (hc j))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hs)
  change M * Matrix.fromBlocks 0 (-1) 1 0 = Matrix.fromBlocks 0 (-1) 1 0 * M
  conv => lhs; rw [← Matrix.fromBlocks_toBlocks M]
  conv => rhs; rw [← Matrix.fromBlocks_toBlocks M]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hB, hE]

theorem realification_complex_rotation (c : I → ℝ) :
    complexMatrixRealification (Complex.I • complexRotationDiagonal c) = weightedRotation c := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [complexMatrixRealification, weightedRotation, complexRotationDiagonal,
      Matrix.diagonal_apply, hij]

theorem realification_commute_weightedRotation_iff (c : I → ℝ) (X : C[I]) :
    Commute (complexMatrixRealification X) (weightedRotation c) ↔
      Commute X (complexRotationDiagonal c) := by
  rw [← realification_complex_rotation]
  change complexMatrixRealification X * complexMatrixRealification _ =
      complexMatrixRealification _ * complexMatrixRealification X ↔ _
  rw [← map_mul, ← map_mul, complexMatrixRealification_injective.eq_iff]
  change X * (Complex.I • complexRotationDiagonal c) =
      (Complex.I • complexRotationDiagonal c) * X ↔ _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ Complex.I_ne_zero |>.eq_iff

def complexDiagonalCentralizer (c : I → ℝ) : LieSubalgebra ℝ C[I] where
  carrier := {X | ⁅complexRotationDiagonal c, X⁆ = 0}
  zero_mem' := lie_zero _
  add_mem' := by
    intro X Y hX hY
    change ⁅complexRotationDiagonal c, X + Y⁆ = 0
    rw [lie_add, hX, hY, add_zero]
  smul_mem' := by
    intro a X hX
    change ⁅complexRotationDiagonal c, a • X⁆ = 0
    rw [lie_smul, hX, smul_zero]
  lie_mem' := by
    intro X Y hX hY
    change ⁅complexRotationDiagonal c, ⁅X, Y⁆⁆ = 0
    rw [leibniz_lie, hX, hY, zero_lie, lie_zero, add_zero]

def unitaryWeightedCentralizer (D : Matrix I I ℝ) (c : I → ℝ) : LieSubalgebra ℝ C[I] :=
  unitarySignatureLie D ⊓ complexDiagonalCentralizer c

def orthogonalWeightedCentralizer (D : Matrix I I ℝ) (c : I → ℝ) : LieSubalgebra ℝ M[I] :=
  skewAdjointMatricesLieSubalgebra (doubledRealForm D) ⊓ realMatrixCentralizer (weightedRotation c)

theorem mem_complexDiagonalCentralizer_iff (c : I → ℝ) (X : C[I]) :
    X ∈ complexDiagonalCentralizer c ↔ ∀ i j, c i ≠ c j → X i j = 0 := by
  change complexRotationDiagonal c * X - X * complexRotationDiagonal c = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he i j hij
    have hij' : (c i : ℂ) - (c j : ℂ) ≠ 0 := by
      simpa only [sub_ne_zero, ne_eq, Complex.ofReal_inj] using hij
    have he' := congrFun (congrFun he i) j
    simp only [complexRotationDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at he'
    have hz : ((c i : ℂ) - (c j : ℂ)) * X i j = 0 := by
      linear_combination he'
    exact (mul_eq_zero.mp hz).resolve_left hij'
  · intro h
    ext i j
    simp only [complexRotationDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : c i = c j
    · rw [he, mul_comm]
    · rw [h i j he, mul_zero, zero_mul]

def unitaryWeightedCentralizerHom (D : Matrix I I ℝ) (c : I → ℝ) :
    unitaryWeightedCentralizer D c →ₗ⁅ℝ⁆ orthogonalWeightedCentralizer D c where
  toFun X := ⟨complexMatrixRealification X.val, X.property.1, by
    change weightedRotation c * complexMatrixRealification X.val -
      complexMatrixRealification X.val * weightedRotation c = 0
    apply sub_eq_zero.mpr
    apply Eq.symm
    apply (realification_commute_weightedRotation_iff c X.val).mpr
    exact (sub_eq_zero.mp (show complexRotationDiagonal c * X.val -
      X.val * complexRotationDiagonal c = 0 from X.property.2)).symm⟩
  map_add' X Y := Subtype.ext (map_add complexMatrixRealification X.val Y.val)
  map_smul' a X := Subtype.ext (map_smul complexMatrixRealification a X.val)
  map_lie' {X Y} := by
    apply Subtype.ext
    exact (complexMatrixRealification (ι := I)).toLieHom.map_lie X.val Y.val

theorem unitaryWeightedCentralizerHom_bijective (D : Matrix I I ℝ)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    Function.Bijective (unitaryWeightedCentralizerHom D c) := by
  constructor
  · intro X Y he
    exact Subtype.ext (complexMatrixRealification_injective (congrArg Subtype.val he))
  · intro M
    have hw : Commute M.val (weightedRotation c) :=
      (sub_eq_zero.mp (show weightedRotation c * M.val - M.val * weightedRotation c = 0
        from M.property.2)).symm
    obtain ⟨X, hX⟩ := exists_realification_of_commute_J M.val
      (commute_weightedRotation_implies_commute_J c hc M.val hw)
    have hu : X ∈ unitarySignatureLie D := by
      change complexMatrixRealification X ∈ skewAdjointMatricesLieSubalgebra (doubledRealForm D)
      rw [hX]
      exact M.property.1
    have hcX : X ∈ complexDiagonalCentralizer c := by
      change complexRotationDiagonal c * X - X * complexRotationDiagonal c = 0
      apply sub_eq_zero.mpr
      apply Eq.symm
      apply (realification_commute_weightedRotation_iff c X).mp
      rwa [hX]
    exact ⟨⟨X, hu, hcX⟩, Subtype.ext hX⟩

def unitaryWeightedCentralizerEquiv (D : Matrix I I ℝ) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    unitaryWeightedCentralizer D c ≃ₗ⁅ℝ⁆ orthogonalWeightedCentralizer D c :=
  LieEquiv.ofBijective (unitaryWeightedCentralizerHom D c)
    (unitaryWeightedCentralizerHom_bijective D c hc)

theorem unitaryWeightedCentralizerEquiv_apply (D : Matrix I I ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 < c i) (X : unitaryWeightedCentralizer D c) :
    (unitaryWeightedCentralizerEquiv D c hc X).val = complexMatrixRealification X.val := rfl

end ClassicalFPP.SectionSix
