import ClassicalFPP.SectionFourOriginalPositiveDeterminant
import ClassicalFPP.ParabolicCoordinateConjugation

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "g" => ℂ ⊗[ℝ] spR
local notation "N" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ

/-- The actual symplectic complexification respects its original real form. -/
theorem symplecticComplexification_conjugation (Y : g) :
    (symplecticComplexification (complexificationConjugation spR Y)).val =
      (symplecticComplexification Y).val.map (starRingEnd ℂ) := by
  induction Y using TensorProduct.induction_on with
  | zero => ext i j; simp
  | add Y Z hY hZ =>
    simp only [map_add]
    ext i j
    have hy := congrArg (fun T : N ↦ T i j) hY
    have hz := congrArg (fun T : N ↦ T i j) hZ
    change (symplecticComplexification (complexificationConjugation spR Y)).val i j +
        (symplecticComplexification (complexificationConjugation spR Z)).val i j =
      (starRingEnd ℂ) ((symplecticComplexification Y).val i j +
        (symplecticComplexification Z).val i j)
    rw [map_add]
    exact congrArg₂ (· + ·) hy hz
  | tmul z X =>
    rw [complexificationConjugation_tmul, symplecticComplexification_tmul,
      symplecticComplexification_tmul]
    ext i j
    simp [symplecticRealInclusion, Matrix.smul_apply]

variable (c : Fin r → ℝ)

/-- The original real rotation centralizer is preserved by real conjugation. -/
theorem originalRotationLeviLie_conjugation_mem (Y : g)
    (hY : Y ∈ originalRotationLeviLie r c) :
    complexificationConjugation spR Y ∈ originalRotationLeviLie r c := by
  rw [mem_originalRotationLeviLie_matrix, symplecticComplexification_conjugation]
  have h := congrArg (fun T : N ↦ T.map (starRingEnd ℂ))
    ((mem_originalRotationLeviLie_matrix r c Y).mp hY).eq
  have hH : ((weightedRotation c).map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
      (weightedRotation c).map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [Matrix.map_mul, Matrix.map_mul, hH] at h
  exact h

/-- Restriction of the original real conjugation to the actual rotation Levi. -/
def originalRotationLeviConjugation :
    originalRotationLeviLie r c ≃ₛₗ[starRingEnd ℂ] originalRotationLeviLie r c where
  toFun Y := ⟨complexificationConjugation spR Y.val,
    originalRotationLeviLie_conjugation_mem r c Y.val Y.property⟩
  invFun Y := ⟨complexificationConjugation spR Y.val,
    originalRotationLeviLie_conjugation_mem r c Y.val Y.property⟩
  left_inv Y := Subtype.ext (complexificationConjugation_involutive spR Y.val)
  right_inv Y := Subtype.ext (complexificationConjugation_involutive spR Y.val)
  map_add' Y Z := Subtype.ext (map_add (complexificationConjugation spR) Y.val Z.val)
  map_smul' z Y := Subtype.ext (complexificationConjugation_smul spR z Y.val)

theorem originalRotationLeviConjugation_involutive :
    Function.Involutive (originalRotationLeviConjugation r c) :=
  fun Y ↦ Subtype.ext (complexificationConjugation_involutive spR Y.val)

theorem originalRotationLeviConjugation_bracket (Y Z : originalRotationLeviLie r c) :
    originalRotationLeviConjugation r c ⁅Y, Z⁆ =
      ⁅originalRotationLeviConjugation r c Y, originalRotationLeviConjugation r c Z⁆ :=
  Subtype.ext ((complexificationConjugation spR).map_lie Y.val Z.val)

end ClassicalFPP.SectionFour
