import AlgebraicFPP.Symplectic.PieriPoints
import ClassicalFPP.SectionFourNativeCompactCurveDifferential
import ClassicalFPP.SectionFourUnitaryHighestDifferential
import ClassicalFPP.SectionFourOriginalCompactHighestCriterion

/-! A diagonal character and an upper unipotent fixed vector give the
highest-vector equations in the original compact Lie algebra. -/

noncomputable section
open WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "A[" r "]" => compactSymplecticCoordinateAlgebra r
local notation "G[" r "]" => Matrix.GeneralLinearGroup (Fin r) ℂ
local notation "V[" r "]" => Fin r → ℂ

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

private theorem diagonal_deriv (x : Fin n → ℂ) :
    HasDerivAt (fun t ↦ (compactDiagonalCurve x t).val) (diagonal x) 0 := by
  have he : HasDerivAt (fun t : ℝ ↦ fun i ↦ Complex.exp ((t : ℂ) * x i)) x 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := compactDiagonalCurve_entry_derivative x i i
    change HasDerivAt (fun t : ℝ ↦ diagonal (fun k ↦ Complex.exp ((t : ℂ) * x k)) i i)
      (diagonal x i i) 0 at h
    simpa only [diagonal_apply_eq] using h
  let L := ((diagonalLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ)
  exact L.hasFDerivAt.comp_hasDerivAt 0 he

private theorem upper_deriv (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ i j, ¬ i < j → X i j = 0) :
    HasDerivAt (fun t ↦ (compactUpperCurve X hX t).val) X 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  change HasDerivAt (fun t : ℝ ↦ 1 + (t : ℂ) • X) X 0
  simpa only [one_smul] using ((h.smul_const X).const_add (1 : Matrix (Fin n) (Fin n) ℂ))

theorem RowHighest.native {τ : CompactType A[n]} {a : Fin n → ℤ} (h : RowHighest τ a) :
    (originalNativeCompactWeightData n).IsHighestWeight τ
      (originalNativeCompactWeight n (fun i ↦ (a i : ℂ))) := by
  obtain ⟨v,hv,hd,hu⟩ := h
  refine originalCompactType_highest_of_matrix_equations n τ _ v hv ?_ ?_
  · intro x
    have h₁ := nativeCompactCurve_orbit_hasDerivAt n _ (compactDiagonalCurve_smooth x)
      (compactDiagonalCurve_zero x) _ (diagonal_deriv x) τ.action v
    have he (t : ℝ) : act τ.action (compactDiagonalCurve x t) v =
        exponentialIntegerCharacter a x t • v :=
      hd _ (fun i ↦ Units.mk0 (Complex.exp ((t : ℂ) * x i)) (Complex.exp_ne_zero _)) rfl
    change HasDerivAt (fun t ↦ act τ.action (compactDiagonalCurve x t) v) _ _ at h₁
    simp only [he] at h₁
    exact h₁.unique ((hasDerivAt_exponentialIntegerCharacter a x).smul_const v)
  intro X hX
  have hzero : ∀ i j, ¬ i < j → X i j = 0 := fun i j h ↦ hX i j (le_of_not_gt h)
  have h₁ := nativeCompactCurve_orbit_hasDerivAt n _ (compactUpperCurve_smooth X hzero)
    (compactUpperCurve_zero X hzero) _ (upper_deriv X hzero) τ.action v
  have he (t : ℝ) : act τ.action (compactUpperCurve X hzero t) v = v :=
    hu _ (compactUpperCurve_unipotent X hzero t)
  change HasDerivAt (fun t ↦ act τ.action (compactUpperCurve X hzero t) v) _ _ at h₁
  simp only [he] at h₁
  exact h₁.unique (hasDerivAt_const (0 : ℝ) v)

end ClassicalFPP.UnitaryPieri
