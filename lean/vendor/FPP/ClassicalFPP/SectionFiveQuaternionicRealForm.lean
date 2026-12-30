import ClassicalFPP.SectionFiveCompactSymplecticRealForm
import ClassicalFPP.SectionSixUnitaryRealForm

/-! The signature symplectic real Lie algebra inside the complex symplectic algebra. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Matrix LieAlgebra ClassicalFPP.SectionSix

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "H[" ε "]" => doubledRealForm (Matrix.diagonal ε)
local notation "HC[" ε "]" => (H[ε]).map (algebraMap ℝ ℂ)

omit [Fintype I] in
theorem quaternionicSignatureForm_complex (ε : I → ℝ) :
    HC[ε] = Matrix.diagonal (Sum.elim (fun i ↦ (ε i : ℂ)) (fun i ↦ (ε i : ℂ))) := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [doubledRealForm, Matrix.fromBlocks, hij]

omit [Fintype I] in
theorem quaternionicSignatureForm_star (ε : I → ℝ) : star HC[ε] = HC[ε] := by
  rw [quaternionicSignatureForm_complex]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [Matrix.star_apply, hij, eq_comm]

theorem quaternionicSignatureForm_square (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    HC[ε] * HC[ε] = 1 := by
  rw [quaternionicSignatureForm_complex, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i with
  | inl i => change (ε i : ℂ) * (ε i : ℂ) = 1; exact_mod_cast hε i
  | inr i => change (ε i : ℂ) * (ε i : ℂ) = 1; exact_mod_cast hε i

private def symplecticRealMatrixIncl : g →ₗ⁅ℝ⁆ Matrix (I ⊕ I) (I ⊕ I) ℂ where
  toLinearMap := (LieAlgebra.Symplectic.sp I ℂ).incl.toLinearMap.restrictScalars ℝ
  map_lie' := rfl

def quaternionicSymplecticRealLie (ε : I → ℝ) : LieSubalgebra ℝ g :=
  (unitarySignatureLie H[ε]).comap symplecticRealMatrixIncl

theorem quaternionicSymplecticRealLie_mem (ε : I → ℝ) (X : g) :
    X ∈ quaternionicSymplecticRealLie ε ↔ star X.val * HC[ε] + HC[ε] * X.val = 0 :=
  mem_unitarySignatureLie_iff H[ε] X.val

theorem quaternionicSymplecticConjugation_mem (ε : I → ℝ) (X : g) :
    unitarySignatureConjugation H[ε] X.val ∈ LieAlgebra.Symplectic.sp I ℂ := by
  let H := HC[ε]
  have ht : H.transpose = H := by
    dsimp only [H]
    rw [quaternionicSignatureForm_complex]
    exact Matrix.diagonal_transpose _
  have hJ : H * Matrix.J I ℂ = Matrix.J I ℂ * H := by
    dsimp only [H]
    rw [quaternionicSignatureForm_complex]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.J, Matrix.fromBlocks,
        hij]
  have hs := symplectic_conjTranspose_mem X
  change star X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at hs
  change unitarySignatureConjugation H[ε] X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hs ⊢
  change (star X.val).transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-star X.val) at hs
  change (-H * star X.val * H).transpose * Matrix.J I ℂ =
    Matrix.J I ℂ * (-(-H * star X.val * H))
  clear_value H
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, ht, neg_mul, neg_neg, Matrix.mul_assoc]
  calc
    -(H * ((star X.val).transpose * (H * Matrix.J I ℂ))) =
        -(H * ((star X.val).transpose * Matrix.J I ℂ) * H) := by
      rw [hJ]
      simp only [Matrix.mul_assoc]
    _ = (H * Matrix.J I ℂ) * (star X.val * H) := by
      rw [hs]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = Matrix.J I ℂ * (H * (star X.val * H)) := by
      rw [hJ]
      simp only [Matrix.mul_assoc]

def quaternionicRealUnitaryIncl (ε : I → ℝ) :
    quaternionicSymplecticRealLie ε →ₗ⁅ℝ⁆ unitarySignatureLie H[ε] where
  toFun X := ⟨X.val.val, X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem quaternionicRealUnitaryIncl_injective (ε : I → ℝ) :
    Function.Injective (quaternionicRealUnitaryIncl ε) := by
  intro X Y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun Z : unitarySignatureLie H[ε] ↦ Z.val) h

def quaternionicSymplecticRealPart (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (X : g) : quaternionicSymplecticRealLie ε :=
  ⟨⟨(unitarySignatureRealPart H[ε] (quaternionicSignatureForm_star ε)
    (quaternionicSignatureForm_square ε hε) X.val).val,
    (LieAlgebra.Symplectic.sp I ℂ).smul_mem _
      ((LieAlgebra.Symplectic.sp I ℂ).add_mem X.property (quaternionicSymplecticConjugation_mem ε X))⟩,
    (unitarySignatureRealPart H[ε] (quaternionicSignatureForm_star ε)
      (quaternionicSignatureForm_square ε hε) X.val).property⟩

def quaternionicSymplecticImagPart (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (X : g) : quaternionicSymplecticRealLie ε :=
  ⟨⟨(unitarySignatureImagPart H[ε] (quaternionicSignatureForm_star ε)
    (quaternionicSignatureForm_square ε hε) X.val).val,
    (LieAlgebra.Symplectic.sp I ℂ).smul_mem _
      ((LieAlgebra.Symplectic.sp I ℂ).sub_mem X.property (quaternionicSymplecticConjugation_mem ε X))⟩,
    (unitarySignatureImagPart H[ε] (quaternionicSignatureForm_star ε)
      (quaternionicSignatureForm_square ε hε) X.val).property⟩

theorem quaternionicSymplectic_parts (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) (X : g) :
    (quaternionicSymplecticRealPart ε hε X : g) +
      Complex.I • (quaternionicSymplecticImagPart ε hε X : g) = X :=
  Subtype.ext (unitarySignature_matrix_eq_parts H[ε] (quaternionicSignatureForm_star ε)
    (quaternionicSignatureForm_square ε hε) X.val).symm

end ClassicalFPP.SectionFive
