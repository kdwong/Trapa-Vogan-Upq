import ClassicalFPP.SectionFourCompactFactorBlocks

noncomputable section
open Matrix TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (p q : ℕ) (a : ℝ)
local notation "Op" => coordinateHopfAlgebra ℂ p
local notation "Oq" => coordinateHopfAlgebra ℂ q
local notation "T" => Op ⊗[ℂ] Oq
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a

def compactFactorBlockUnit {S : Type*} [CommRing S]
    (A : Matrix.GeneralLinearGroup (Fin p) S) (D : Matrix.GeneralLinearGroup (Fin q) S) :
    Matrix.GeneralLinearGroup (Fin (p + q)) S :=
  Units.map (compactFactorMatrixBlocks p q S).symm.toMonoidHom (compactBlockDiagonalUnit A D)

theorem compactFactorBlockUnit_blocks {S : Type*} [CommRing S]
    (A : Matrix.GeneralLinearGroup (Fin p) S) (D : Matrix.GeneralLinearGroup (Fin q) S) :
    compactFactorMatrixBlocks p q S (compactFactorBlockUnit p q A D).val =
      Matrix.fromBlocks A.val 0 0 D.val :=
  (compactFactorMatrixBlocks p q S).apply_symm_apply _

theorem compactFactorBlockUnit_commute {S : Type} [CommRing S] [Algebra ℂ S]
    (A : Matrix.GeneralLinearGroup (Fin p) S) (D : Matrix.GeneralLinearGroup (Fin q) S) :
    Commute (compactFactorBlockUnit p q A D).val
      (Matrix.diagonal (fun i ↦ algebraMap ℝ S (compactFactorSignedLevel p q a i))) := by
  change _ * _ = _ * _
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  have h := congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) S ↦ M i j)
    (compactFactorBlockUnit_blocks p q A D)
  change (compactFactorBlockUnit p q A D).val (finSumFinEquiv i) (finSumFinEquiv j) = _ at h
  rw [h]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [compactFactorSignedLevel, Matrix.fromBlocks, mul_comm]

def compactFactorProductUnit : Matrix.GeneralLinearGroup (Fin (p + q)) T :=
  compactFactorBlockUnit p q
    (Matrix.GeneralLinearGroup.map
      (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T).toRingHom (generalLinearUniversalUnit p))
    (Matrix.GeneralLinearGroup.map
      (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T).toRingHom (generalLinearUniversalUnit q))

theorem compactFactorProductUnit_blocks :
    compactFactorMatrixBlocks p q T (compactFactorProductUnit p q).val = Matrix.fromBlocks
      ((genericMatrix ℂ p).map (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T)) 0 0
      ((genericMatrix ℂ q).map (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T)) :=
  compactFactorBlockUnit_blocks p q _ _

def compactFactorReverseCoordinateHom : B →ₐ[ℂ] T :=
  compactLeviComplexCoordinateEval (p + q) (compactFactorSignedLevel p q a)
    (compactFactorProductUnit p q) (compactFactorBlockUnit_commute p q a _ _)

theorem compactFactorReverseCoordinateHom_matrix :
    (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val.map
      (compactFactorReverseCoordinateHom p q a) = (compactFactorProductUnit p q).val :=
  compactLeviComplexCoordinateEval_upperBlock (p + q) (compactFactorSignedLevel p q a) _ _

theorem compactFactorReverseCoordinateHom_top (ha : 0 < a) :
    (compactFactorTopGeneralLinear p q a ha).val.map (compactFactorReverseCoordinateHom p q a) =
      (genericMatrix ℂ p).map (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T) := by
  have h := congrArg (compactFactorMatrixBlocks p q T)
    (compactFactorReverseCoordinateHom_matrix p q a)
  rw [← compactFactorMatrixBlocks_map p q (compactFactorReverseCoordinateHom p q a)
    (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val,
    compactFactorProductUnit_blocks] at h
  exact congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) T ↦ M.toBlocks₁₁) h

theorem compactFactorReverseCoordinateHom_bottom (ha : 0 < a) :
    (compactFactorBottomGeneralLinear p q a ha).val.map (compactFactorReverseCoordinateHom p q a) =
      (genericMatrix ℂ q).map (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T) := by
  have h := congrArg (compactFactorMatrixBlocks p q T)
    (compactFactorReverseCoordinateHom_matrix p q a)
  rw [← compactFactorMatrixBlocks_map p q (compactFactorReverseCoordinateHom p q a)
    (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val,
    compactFactorProductUnit_blocks] at h
  exact congrArg (fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) T ↦ M.toBlocks₂₂) h

def compactFactorForwardCoordinateHom (ha : 0 < a) : T →ₐ[ℂ] B :=
  Algebra.TensorProduct.lift
    (generalLinearToPoint (R := ℂ) p (compactFactorTopGeneralLinear p q a ha)).ofConv
    (generalLinearToPoint (R := ℂ) q (compactFactorBottomGeneralLinear p q a ha)).ofConv
    (fun _ _ ↦ Commute.all _ _)

theorem compactFactorForwardCoordinateHom_top (ha : 0 < a) :
    (genericMatrix ℂ p).map ((compactFactorForwardCoordinateHom p q a ha).comp
      (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T)) =
        (compactFactorTopGeneralLinear p q a ha).val := by
  ext i j
  change compactFactorForwardCoordinateHom p q a ha
    (genericMatrix ℂ p i j ⊗ₜ[ℂ] (1 : Oq)) = _
  rw [compactFactorForwardCoordinateHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    genericMatrix_apply]
  exact generalLinearToPoint_apply (R := ℂ) p _ i j

theorem compactFactorForwardCoordinateHom_bottom (ha : 0 < a) :
    (genericMatrix ℂ q).map ((compactFactorForwardCoordinateHom p q a ha).comp
      (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T)) =
        (compactFactorBottomGeneralLinear p q a ha).val := by
  ext i j
  change compactFactorForwardCoordinateHom p q a ha
    ((1 : Op) ⊗ₜ[ℂ] genericMatrix ℂ q i j) = _
  rw [compactFactorForwardCoordinateHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    genericMatrix_apply]
  exact generalLinearToPoint_apply (R := ℂ) q _ i j

theorem compactFactorForwardCoordinateHom_matrix (ha : 0 < a) :
    (compactFactorProductUnit p q).val.map (compactFactorForwardCoordinateHom p q a ha) =
      (compactLeviUniversalGeneralLinear (p + q) (compactFactorSignedLevel p q a)).val := by
  apply (compactFactorMatrixBlocks p q B).injective
  rw [← compactFactorMatrixBlocks_map p q (compactFactorForwardCoordinateHom p q a ha)
    (compactFactorProductUnit p q).val, compactFactorProductUnit_blocks, Matrix.fromBlocks_map]
  have ht : ((genericMatrix ℂ p).map (Algebra.TensorProduct.includeLeft : Op →ₐ[ℂ] T)).map
      (compactFactorForwardCoordinateHom p q a ha) = (compactFactorTopGeneralLinear p q a ha).val :=
    compactFactorForwardCoordinateHom_top p q a ha
  have hb : ((genericMatrix ℂ q).map (Algebra.TensorProduct.includeRight : Oq →ₐ[ℂ] T)).map
      (compactFactorForwardCoordinateHom p q a ha) = (compactFactorBottomGeneralLinear p q a ha).val :=
    compactFactorForwardCoordinateHom_bottom p q a ha
  rw [ht, hb, Matrix.map_zero _ (map_zero (compactFactorForwardCoordinateHom p q a ha))]
  exact (compactFactorUniversalBlocks_reassemble p q a ha).symm

end ClassicalFPP.SectionFour
