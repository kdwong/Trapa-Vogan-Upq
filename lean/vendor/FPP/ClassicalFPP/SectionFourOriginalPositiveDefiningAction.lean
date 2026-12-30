import ClassicalFPP.SectionFourOriginalPositiveLieCoordinates

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "N" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ

private theorem matrix_intertwines_of_conjugation (Q R X Z : N)
    (hQ : Q * R = 1) (h : R * X * Q = Z) : X * Q = Q * Z := by
  calc
    _ = (Q * R) * (X * Q) := by rw [hQ, Matrix.one_mul]
    _ = Q * (R * X * Q) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]

private theorem leviMatrix_mulVec (A : M) (x : Fin r → ℂ) :
    symplecticLeviMatrix A *ᵥ Sum.elim x 0 = Sum.elim (A *ᵥ x) 0 := by
  ext (i | i) <;> simp [symplecticLeviMatrix, Matrix.fromBlocks_mulVec,
    Matrix.mulVec, dotProduct, Function.comp_def]

variable (c ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
  (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i)
local notation "L" => originalRotationLeviLie r c
local notation "A" => originalPositiveLeviLieEquiv r c ε hε a ha hc

theorem originalPositiveLeviMatrix_intertwines (Y : L) (x : Fin r → ℂ) :
    (symplecticComplexification Y.val).val *ᵥ signedRotationEigenEmbedding r ε x =
      signedRotationEigenEmbedding r ε ((A Y) *ᵥ x) := by
  have h := congrArg Subtype.val (originalPositiveLeviLieEquiv_Levi r c ε hε a ha hc Y)
  change (signedSymplecticCayley ε hε (symplecticComplexification Y.val)).val =
    symplecticLeviMatrix (A Y) at h
  rw [signedSymplecticCayley_apply] at h
  have hm := matrix_intertwines_of_conjugation r _ _ _ _
    (signedSymplecticCayley_mul_inverse ε hε) h
  have hv := congrArg (fun Z : N ↦ Z *ᵥ Sum.elim x 0) hm
  simp only [← Matrix.mulVec_mulVec] at hv
  rw [signedSymplecticCayleyMatrix_mulVec, leviMatrix_mulVec,
    signedSymplecticCayleyMatrix_mulVec] at hv
  exact hv

variable (hB : ClassicalFPP.RationalComodule.AlgebraicPointsSeparate
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c))
local notation "E" => originalRotationEigenspaceModule r c hB ((a : ℂ) * Complex.I)
local notation "j" => originalSignedEigenEquiv r c hB ε hε a ha hc

theorem originalSignedEigenEquiv_action (Y : L) (x : Fin r → ℂ) :
    (j).symm ((E).action Y (j x)) = (A Y) *ᵥ x := by
  apply (j).injective
  rw [(j).apply_symm_apply]
  apply Subtype.ext
  change (symplecticComplexification Y.val).val *ᵥ signedRotationEigenEmbedding r ε x =
    signedRotationEigenEmbedding r ε ((A Y) *ᵥ x)
  exact originalPositiveLeviMatrix_intertwines r c ε hε a ha hc Y x

theorem eigenMatrix_of_equiv_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : (Fin r → ℂ) ≃ₗ[ℂ] V) (f : Module.End ℂ V) (T : M)
    (hf : ∀ x, e.symm (f (e x)) = T *ᵥ x) :
    LinearMap.toMatrix ((Pi.basisFun ℂ (Fin r)).map e) ((Pi.basisFun ℂ (Fin r)).map e) f = T := by
  ext i k
  rw [LinearMap.toMatrix_apply]
  change e.symm (f (e ((Pi.basisFun ℂ (Fin r)) k))) i = T i k
  rw [hf]
  simp

/-- The action on the actual original eigenspace is the full defining matrix action. -/
theorem originalSignedEigenBasis_action_matrix (Y : L) :
    LinearMap.toMatrix (originalSignedEigenBasis r c hB ε hε a ha hc)
      (originalSignedEigenBasis r c hB ε hε a ha hc) ((E).action Y) = A Y :=
  eigenMatrix_of_equiv_action r j ((E).action Y) (A Y)
    (originalSignedEigenEquiv_action r c ε hε a ha hc hB Y)

def originalPositiveFactorDefiningBasis (p q : ℕ) (a : ℝ) (ha : 0 < a) :=
  originalSignedEigenBasis (p + q) (compactFactorSignedLevel p q a)
    (compactFactorAlgebraicPointsSeparate p q a ha) (compactFactorSigns p q)
    (compactFactorSigns_square p q) a (ne_of_gt ha) (compactFactorSignedLevel_eq_mul_sign p q a)

theorem originalPositiveFactorDefining_action_matrix (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (Y : originalRotationLeviLie (p + q) (compactFactorSignedLevel p q a)) :
    LinearMap.toMatrix (originalPositiveFactorDefiningBasis p q a ha)
      (originalPositiveFactorDefiningBasis p q a ha)
      ((originalPositiveFactorDefiningModule p q a ha).action Y) =
        originalPositiveFactorLieEquiv p q a ha Y :=
  originalSignedEigenBasis_action_matrix (p + q) (compactFactorSignedLevel p q a) (compactFactorSigns p q)
    (compactFactorSigns_square p q) a (ne_of_gt ha) (compactFactorSignedLevel_eq_mul_sign p q a)
    (compactFactorAlgebraicPointsSeparate p q a ha) Y

end ClassicalFPP.SectionFour
