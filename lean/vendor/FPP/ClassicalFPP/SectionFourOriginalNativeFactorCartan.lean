import ClassicalFPP.SectionFourOriginalNativeFactorEntries
import ClassicalFPP.SectionFourMatrixBorel

/-! The actual native unitary Cartan, including its full central coordinate. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "m" => p + q
local notation "c" => compactFactorSignedLevel p q a
local notation "ε" => compactFactorSigns p q
local notation "j" => LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m (c))

/-- The native defining equivalence has precisely the signed original Cartan coordinates. -/
theorem originalNativePositiveLieEquiv_fullCartan (H : originalNativeFullCartan m) :
    originalNativePositiveLieEquiv p q a ha ((j) H) =
      Matrix.diagonal (fun i ↦ ((ε i : ℝ) : ℂ) * originalNativeFullCartanCoordinates m H i) := by
  ext i k
  rw [originalNativePositiveLieEquiv_factorLie, originalContentLeviFactorLie_fullCartan]
  change Matrix.diagonal (fun b : ContentLeviLevelAxes m (c) a ↦
    ((c) b.val / a : ℂ) * originalNativeFullCartanCoordinates m H b.val)
      (originalNativeFactorLevelAxis p q a ha i) (originalNativeFactorLevelAxis p q a ha k) = _
  by_cases hik : i = k
  · subst k
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    congr 1
    change (((c) i : ℝ) : ℂ) / (a : ℂ) = ((ε i : ℝ) : ℂ)
    rw [compactFactorSignedLevel_eq_mul_sign]
    push_cast
    have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
    field_simp
  · rw [Matrix.diagonal_apply_ne _ (fun he ↦ hik (congrArg Subtype.val he)),
      Matrix.diagonal_apply_ne _ hik]

/-- Restriction of the native Lie equivalence to the actual full Cartan. -/
def originalNativeFactorCartanMap :
    originalNativeFullCartan m →ₗ⁅ℂ⁆ matrixDiagonalLie m where
  toFun H := ⟨originalNativePositiveLieEquiv p q a ha ((j) H), by
    rw [originalNativePositiveLieEquiv_fullCartan]
    exact Matrix.isDiag_diagonal _⟩
  map_add' H T := Subtype.ext (by simp only [map_add]; rfl)
  map_smul' z H := Subtype.ext (by simp only [map_smul, RingHom.id_apply]; rfl)
  map_lie' {H T} := Subtype.ext (by simp only [LieHom.map_lie, LieEquiv.map_lie]; rfl)

/-- The actual native Cartan is the full diagonal matrix Cartan. -/
def originalNativeFactorCartanEquiv :
    originalNativeFullCartan m ≃ₗ⁅ℂ⁆ matrixDiagonalLie m :=
  LieEquiv.ofBijective (originalNativeFactorCartanMap p q a ha) (by
    constructor
    · intro H T h
      have he := congrArg Subtype.val h
      have he' := (originalNativePositiveLieEquiv p q a ha).injective he
      exact Subtype.ext (congrArg (fun Y : originalRotationLeviLie m (c) ↦ Y.val) he')
    · intro A
      let H := (originalNativeFullCartanCoordinates m).symm
        (fun i ↦ ((ε i : ℝ) : ℂ) * A.val i i)
      refine ⟨H, Subtype.ext ?_⟩
      change originalNativePositiveLieEquiv p q a ha ((j) H) = A.val
      rw [originalNativePositiveLieEquiv_fullCartan]
      calc
        Matrix.diagonal (fun i ↦ ((ε i : ℝ) : ℂ) * originalNativeFullCartanCoordinates m H i) =
            Matrix.diagonal A.val.diag := by
          congr 1
          funext i
          have heps : ((ε i : ℝ) : ℂ) * ((ε i : ℝ) : ℂ) = 1 := by
            exact_mod_cast compactFactorSigns_square p q i
          change ((ε i : ℝ) : ℂ) *
            (originalNativeFullCartanCoordinates m
              ((originalNativeFullCartanCoordinates m).symm _) i) = A.val i i
          rw [LinearEquiv.apply_symm_apply, ← mul_assoc, heps, one_mul]
        _ = A.val := A.property.diagonal_diag)

end ClassicalFPP.SectionFour
