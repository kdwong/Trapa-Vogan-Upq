import ClassicalFPP.SectionFourRegularGradingParabolic
import ClassicalFPP.SectionFourOriginalNativeFactorCartan
import ClassicalFPP.SectionFourWholeMatrixParameterSeparation
import ClassicalFPP.SectionFourParabolicMatrixPositive

/-! Separation of full shifted general linear parameters, in every rank. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private def increasingPositiveHeight (m : ℕ) (i : Fin m) : ℝ := i.val + 1

private theorem increasingPositiveHeight_regular (m : ℕ) :
    Function.Injective (nativeSignedDiagonal (fun i ↦ (increasingPositiveHeight m i : ℂ))) := by
  intro p q he
  have hr := congrArg Complex.re he
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      congr 1
      apply Fin.ext
      change (i.val : ℝ) + 1 = j.val + 1 at hr
      exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
    | inr j =>
      change (i.val : ℝ) + 1 = -((j.val : ℝ) + 1) at hr
      exfalso
      linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  | inr i =>
    cases q with
    | inl j =>
      change -((i.val : ℝ) + 1) = (j.val : ℝ) + 1 at hr
      exfalso
      linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
    | inr j =>
      congr 1
      apply Fin.ext
      change -((i.val : ℝ) + 1) = -((j.val : ℝ) + 1) at hr
      exact_mod_cast (by linarith : (i.val : ℝ) = j.val)

private theorem fullPositiveGrading_apply (m : ℕ) (i : Fin m) :
    compactFactorSignedLevel m 0 1 i = 1 := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin m ⊕ Fin 0 ≃ Fin (m + 0)).surjective i
  cases j with
  | inl j => simp [compactFactorSignedLevel]
  | inr j => exact Fin.elim0 j

private theorem fullPositiveGrading_sign (m : ℕ) :
    compactFactorSignedLevel m 0 1 = (1 : ℝ) • signContentGrading (increasingPositiveHeight m) := by
  funext i
  rw [fullPositiveGrading_apply]
  simp only [Pi.smul_apply, one_smul, signContentGrading]
  exact (Real.sign_of_pos (by
    dsimp [increasingPositiveHeight]
    positivity)).symm

private theorem fullPositiveGrading_ne_zero (m : ℕ) (hm : 0 < m) :
    compactFactorSignedLevel m 0 1 ≠ 0 := by
  intro h
  have he := congrFun h ⟨0, hm⟩
  rw [fullPositiveGrading_apply] at he
  exact one_ne_zero he

/-- The standard full general linear algebra is used as an actual
Siegel Levi. Killing nondegeneracy is used only in its symplectic ambient
algebra and its semisimple derived algebra. -/
private def fullPositiveSiegelParabolic (m : ℕ) (hm : 0 < m) :=
  originalRegularGradingParabolic m (increasingPositiveHeight m)
    (increasingPositiveHeight_regular m) (compactFactorSignedLevel m 0 1)
    (fullPositiveGrading_ne_zero m hm)
    (originalRegularGrading_sign_adapted m (increasingPositiveHeight m)
      (increasingPositiveHeight_regular m) 1 zero_lt_one _ (fullPositiveGrading_sign m))

section PositiveRank
variable (m : ℕ) (hm : 0 < m)
local notation "Q" => fullPositiveSiegelParabolic m hm
local notation "e" => originalNativePositiveLieEquiv m 0 1 zero_lt_one
local notation "r" => originalNativeFactorCartanEquiv m 0 1 zero_lt_one
local notation "v" => increasingPositiveHeight m
include m hm

private theorem fullPositiveSiegel_square :
    (matrixDiagonalLie m).incl.comp (r).toLieHom =
      (e).toLieHom.comp (LieSubalgebra.inclusion (Q).cartan_le_levi) := rfl

private theorem fullPositiveSiegel_positiveElement :
    ((r) (Q).C.positiveElement).val = Matrix.diagonal (fun i ↦ ((v) i : ℂ)) := by
  change (e) ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m
    (compactFactorSignedLevel m 0 1))) (originalNativeFullCartanParameter m (v))) = _
  rw [originalNativePositiveLieEquiv_fullCartan]
  congr 1
  funext i
  rw [show compactFactorSigns m 0 i = 1 from fullPositiveGrading_apply m i]
  simpa only [Nat.add_zero, originalNativeFullCartanParameter, Complex.ofReal_one, one_mul] using
    congrFun (originalNativeFullCartanCoordinates_parameter m (v)) i

private theorem increasingPositiveHeight_strictMono : StrictMono (v) := by
  intro i j hij
  change (i.val : ℝ) + 1 < j.val + 1
  have hv : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

private theorem fullPositiveSiegel_lower_positive (x : matrixLowerStrictLie m) :
    (e).symm x.val ∈ (Q).leviPositiveRootSubalgebra :=
  productMatrix_lowerSection_positive (Q) m (lieEquivProdBot (e).symm) (r).toLieHom
    (fullPositiveSiegel_square m hm) (v) (increasingPositiveHeight_strictMono m hm)
    (fullPositiveSiegel_positiveElement m hm) x

private theorem fullPositiveSiegel_positive_lower (x : (Q).leviPositiveRootSubalgebra) :
    (e) (x : (Q).l) ∈ matrixLowerStrictLie m := by
  have hH : (e) ((LieSubalgebra.inclusion (Q).cartan_le_levi) (Q).C.positiveElement) =
      Matrix.diagonal (fun i ↦ ((v) i : ℂ)) :=
    (DFunLike.congr_fun (fullPositiveSiegel_square m hm) (Q).C.positiveElement).symm.trans
      (fullPositiveSiegel_positiveElement m hm)
  have h := leviPositive_projection_matrixHeight (Q) m (v) (e).toLieHom hH x
  intro i j hij
  exact h i j (not_lt_of_ge ((increasingPositiveHeight_strictMono m hm).monotone hij))

end PositiveRank

/-- Two shifted full central characters acting on the same nonzero
matrix module determine the same parameter multiset, including rank zero. -/
theorem matrixShifted_parameter_permutation (m : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (hv : v ≠ 0)
    (Λ Μ : Fin m → ℂ)
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie m))
    (hπ : IsMatrixLowerCartanProjection m π)
    (hΛ : HasInfinitesimalCharacter d (matrixShiftedCartanCharacter m π Λ))
    (hΜ : HasInfinitesimalCharacter d (matrixShiftedCartanCharacter m π Μ)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, Λ (σ i) = Μ i := by
  cases m with
  | zero => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    exact wholeMatrix_parameter_permutation (fullPositiveSiegelParabolic (m + 1) (Nat.succ_pos m))
      (m + 1) (originalNativePositiveLieEquiv (m + 1) 0 1 zero_lt_one)
      (originalNativeFactorCartanEquiv (m + 1) 0 1 zero_lt_one)
      (fullPositiveSiegel_square (m + 1) (Nat.succ_pos m))
      (fullPositiveSiegel_lower_positive (m + 1) (Nat.succ_pos m))
      (fullPositiveSiegel_positive_lower (m + 1) (Nat.succ_pos m)) d v hv Λ Μ π hπ hΛ hΜ

end ClassicalFPP.SectionFour
