import ClassicalFPP.SectionFourOriginalGradedLevi
import Mathlib.Data.Real.Sign

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

/-- The grading which combines all nonzero absolute content levels. -/
def signContentGrading {I : Type*} (c : I → ℝ) : I → ℝ := fun i ↦ Real.sign (c i)

theorem signContentGrading_values {I : Type*} (c : I → ℝ) (i : I) :
    signContentGrading c i = -1 ∨ signContentGrading c i = 0 ∨
      signContentGrading c i = 1 := Real.sign_apply_eq _

theorem signContentGrading_eq_one_iff {I : Type*} {c : I → ℝ} {i : I} :
    signContentGrading c i = 1 ↔ 0 < c i := by
  change Real.sign (c i) = 1 ↔ 0 < c i
  rcases lt_trichotomy (c i) 0 with h | h | h
  · norm_num [Real.sign_of_neg h, h.not_gt]
  · simp [h]
  · simp [Real.sign_of_pos h, h]

theorem signContentGrading_eq_neg_one_iff {I : Type*} {c : I → ℝ} {i : I} :
    signContentGrading c i = -1 ↔ c i < 0 := by
  change Real.sign (c i) = -1 ↔ c i < 0
  rcases lt_trichotomy (c i) 0 with h | h | h
  · simp [Real.sign_of_neg h, h]
  · simp [h]
  · norm_num [Real.sign_of_pos h, h.not_gt]

private theorem realSign_monotone : Monotone Real.sign := by
  intro x y h
  simp only [Real.sign]
  split_ifs <;> linarith

theorem signContentGrading_antitone {I : Type*} [Preorder I] (c : I → ℝ)
    (hc : Antitone c) : Antitone (signContentGrading c) :=
  fun _ _ hij ↦ realSign_monotone (hc hij)

theorem signContentGrading_ne_zero {I : Type*} (c : I → ℝ) (hc : c ≠ 0) :
    signContentGrading c ≠ 0 := by
  intro h
  apply hc
  funext i
  exact Real.sign_eq_zero_iff.mp (congrFun h i)

theorem signedRealDiagonal_signContentGrading {I : Type*} (c : I → ℝ) (p : I ⊕ I) :
    signedRealDiagonal (signContentGrading c) p = Real.sign (signedRealDiagonal c p) := by
  cases p <;> simp [signedRealDiagonal, signContentGrading, Real.sign_neg]

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "𝔱" => originalNativeFullCartan n

/-- A root nonnegative on the contents remains nonnegative on their signs. -/
theorem signContentGrading_root_nonnegative (c : Fin n → ℝ) (α : (𝔱).root)
    (hα : 0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n (signContentGrading c))).re := by
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  rw [he] at hα ⊢
  rw [signedRealDiagonal_signContentGrading, signedRealDiagonal_signContentGrading]
  exact sub_nonneg.mpr (realSign_monotone (sub_nonneg.mp hα))

theorem originalCoarseContentGrading_adapted (μ : Fin n → ℤ) (hμ : Antitone μ)
    (α : (𝔱).root) (hα : (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n
      (signContentGrading (signedContent μ)))).re :=
  signContentGrading_root_nonnegative n _ α (originalContentGrading_adapted n μ hμ α hα)

/-- The fine content parabolic is contained in the coarse sign parabolic. -/
theorem originalGradedParabolic_le_signContent (c : Fin n → ℝ) :
    originalGradedParabolic n c ≤ originalGradedParabolic n (signContentGrading c) := by
  change (originalGradedParabolic n c).toSubmodule ≤
    (originalGradedParabolic n (signContentGrading c)).toSubmodule
  rw [originalGradedParabolic_root_space, originalGradedParabolic_root_space]
  refine sup_le le_sup_left (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
  exact le_sup_of_le_right (le_iSup_of_le α
    (le_iSup_of_le (signContentGrading_root_nonnegative n c α hα) le_rfl))

end ClassicalFPP.SectionFour
