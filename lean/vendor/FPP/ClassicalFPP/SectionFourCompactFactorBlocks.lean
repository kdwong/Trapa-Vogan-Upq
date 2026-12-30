import ClassicalFPP.SectionFourCompactBlockUnits

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

def compactFactorSignedLevel (p q : ℕ) (a : ℝ) : Fin (p + q) → ℝ :=
  Sum.elim (fun _ : Fin p ↦ a) (fun _ : Fin q ↦ -a) ∘ finSumFinEquiv.symm

def compactFactorMatrixBlocks (p q : ℕ) (S : Type*) [CommRing S] :
    Matrix (Fin (p + q)) (Fin (p + q)) S ≃ₐ[S]
      Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) S :=
  Matrix.reindexAlgEquiv S S finSumFinEquiv.symm

theorem compactFactorMatrixBlocks_map (p q : ℕ) {S T : Type*} [CommRing S] [CommRing T]
    (f : S → T) (X : Matrix (Fin (p + q)) (Fin (p + q)) S) :
    (compactFactorMatrixBlocks p q S X).map f = compactFactorMatrixBlocks p q T (X.map f) := rfl

abbrev compactFactorCoordinateAlgebra (p q : ℕ) (a : ℝ) :=
  compactLeviCoordinateAlgebra (p + q) (compactFactorSignedLevel p q a)

variable (p q : ℕ) (a : ℝ)
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

def compactFactorUniversalBlocks : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) B :=
  Units.map (compactFactorMatrixBlocks p q B).toMonoidHom
    (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a))

theorem compactFactorUniversalBlocks_off_diagonal (ha : 0 < a) :
    (compactFactorUniversalBlocks p q a).val.toBlocks₁₂ = 0 ∧
      (compactFactorUniversalBlocks p q a).val.toBlocks₂₁ = 0 := by
  constructor
  · ext i j
    change (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val
      (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    apply compactLeviUniversalGeneralLinear_entry_eq_zero
    simp only [compactFactorSignedLevel, Function.comp_apply, finSumFinEquiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr]
    linarith
  · ext i j
    change (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val
      (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0
    apply compactLeviUniversalGeneralLinear_entry_eq_zero
    simp only [compactFactorSignedLevel, Function.comp_apply, finSumFinEquiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr]
    linarith

def compactFactorTopGeneralLinear (ha : 0 < a) : Matrix.GeneralLinearGroup (Fin p) B :=
  compactBlockTopUnit (compactFactorUniversalBlocks p q a)
    (compactFactorUniversalBlocks_off_diagonal p q a ha).1
    (compactFactorUniversalBlocks_off_diagonal p q a ha).2

def compactFactorBottomGeneralLinear (ha : 0 < a) : Matrix.GeneralLinearGroup (Fin q) B :=
  compactBlockBottomUnit (compactFactorUniversalBlocks p q a)
    (compactFactorUniversalBlocks_off_diagonal p q a ha).1
    (compactFactorUniversalBlocks_off_diagonal p q a ha).2

theorem compactFactorUniversalBlocks_reassemble (ha : 0 < a) :
    (compactFactorUniversalBlocks p q a).val = Matrix.fromBlocks
      (compactFactorTopGeneralLinear p q a ha).val 0 0
      (compactFactorBottomGeneralLinear p q a ha).val := by
  exact (congrArg (fun U : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) B ↦ U.val)
    (compactBlockDiagonalUnit_reassemble (compactFactorUniversalBlocks p q a)
      (compactFactorUniversalBlocks_off_diagonal p q a ha).1
      (compactFactorUniversalBlocks_off_diagonal p q a ha).2)).symm

theorem compactFactorUniversalBlocks_inverse (ha : 0 < a) :
    ((compactFactorUniversalBlocks p q a)⁻¹).val = Matrix.fromBlocks
      ((compactFactorTopGeneralLinear p q a ha)⁻¹).val 0 0
      ((compactFactorBottomGeneralLinear p q a ha)⁻¹).val := by
  exact (congrArg (fun U : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) B ↦ (U⁻¹).val)
    (compactBlockDiagonalUnit_reassemble (compactFactorUniversalBlocks p q a)
      (compactFactorUniversalBlocks_off_diagonal p q a ha).1
      (compactFactorUniversalBlocks_off_diagonal p q a ha).2)).symm

end ClassicalFPP.SectionFour
