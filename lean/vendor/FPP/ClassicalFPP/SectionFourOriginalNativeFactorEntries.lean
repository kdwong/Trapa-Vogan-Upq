import ClassicalFPP.SectionFourOriginalFactorProductLie

/-! Identification of the actual native defining map with its full Lie equivalence. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "m" => p + q
local notation "c" => compactFactorSignedLevel p q a
local notation "ε" => compactFactorSigns p q
local notation "L" => originalRotationLeviLie m (c)

private theorem positiveFactor_entry (Y : L) (i k : Fin m) :
    originalPositiveFactorLieEquiv p q a ha Y i k =
      (symplecticComplexification Y.val).val (.inl i) (.inl k) -
        Complex.I * ((ε k : ℝ) : ℂ) *
          (symplecticComplexification Y.val).val (.inl i) (.inr k) := by
  have h := congrFun (originalPositiveLeviMatrix_intertwines m (c) (ε)
    (compactFactorSigns_square p q) a (ne_of_gt ha)
    (compactFactorSignedLevel_eq_mul_sign p q a) Y (Pi.single k 1)) (.inl i)
  have hv : signedRotationEigenEmbedding m (ε) (Pi.single k 1) =
      Pi.single (.inl k) 1 + Pi.single (.inr k) (-(Complex.I * ((ε k : ℝ) : ℂ))) := by
    ext (j | j) <;> by_cases hj : j = k <;>
      simp [signedRotationEigenEmbedding, Pi.single_apply, hj]
  change ((symplecticComplexification Y.val).val *ᵥ
    signedRotationEigenEmbedding m (ε) (Pi.single k 1)) (.inl i) =
      (originalPositiveFactorLieEquiv p q a ha Y *ᵥ Pi.single k 1) i at h
  rw [hv, Matrix.mulVec_add] at h
  simp only [Pi.add_apply, Matrix.mulVec_single, op_smul_eq_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply, mul_one] at h
  simpa only [one_mul, neg_mul, sub_eq_add_neg] using h.symm

/-- Every entry of the actual native unitary Lie equivalence is given
by the original defining symplectic matrix. -/
theorem originalNativePositiveLieEquiv_entry (Y : L) (i k : Fin m) :
    originalNativePositiveLieEquiv p q a ha Y i k =
      -(symplecticComplexification Y.val).val (.inl k) (.inl i) +
        Complex.I * ((ε i : ℝ) : ℂ) *
          (symplecticComplexification Y.val).val (.inl k) (.inr i) := by
  rw [originalNativePositiveLieEquiv_apply]
  change -originalPositiveFactorLieEquiv p q a ha Y k i = _
  rw [positiveFactor_entry]
  ring

/-- All axes occur in the canonical positive signed-level factor. -/
def originalNativeFactorLevelAxis (i : Fin m) : ContentLeviLevelAxes m (c) a :=
  ⟨i, by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [compactFactorSignedLevel, abs_of_pos ha]⟩

/-- The native Lie equivalence is the actual defining factor action,
with its full ordered axes retained. -/
theorem originalNativePositiveLieEquiv_factorLie (Y : L) (i k : Fin m) :
    originalNativePositiveLieEquiv p q a ha Y i k =
      originalContentLeviFactorLie m (c) a ha Y
        (originalNativeFactorLevelAxis p q a ha i) (originalNativeFactorLevelAxis p q a ha k) := by
  rw [originalNativePositiveLieEquiv_entry, originalContentLeviFactorLie_entry]
  have he : (c) i / a = (ε) i := by
    rw [compactFactorSignedLevel_eq_mul_sign]
    simp [ne_of_gt ha]
  change _ = -(symplecticComplexification Y.val).val (.inl k) (.inl i) +
    Complex.I * (((c) i / a : ℝ) : ℂ) *
      (symplecticComplexification Y.val).val (.inl k) (.inr i)
  rw [he]

end ClassicalFPP.SectionFour
