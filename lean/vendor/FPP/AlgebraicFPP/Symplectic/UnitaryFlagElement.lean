import AlgebraicFPP.Symplectic.UnitaryReverse
import AlgebraicFPP.Symplectic.DualSlots

/-! The element reversing both compact flags of a unitary group. -/

noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.UnitaryCompactCoordinates

def reverseRows (p q : ℕ) : Equiv.Perm (Fin (p+q)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (@Fin.revPerm p) (@Fin.revPerm q))).trans
    finSumFinEquiv

variable {p q : ℕ}

theorem reverseRows_sum (x : Fin p ⊕ Fin q) :
    reverseRows p q (finSumFinEquiv x) = finSumFinEquiv (Sum.map Fin.rev Fin.rev x) := by
  simp only [reverseRows,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem reverseRows_twice (i : Fin (p+q)) :
    reverseRows p q (reverseRows p q i) = i := by
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  rw [reverseRows_sum,reverseRows_sum]
  cases x <;> simp

theorem reverseRows_block (d : UnitaryBlockDatum p q) (i : Fin (p+q)) :
    d.dual.coordinateBlock (reverseRows p q i) = (d.coordinateBlock i).rev := by
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  rw [reverseRows_sum]
  cases x <;> simp [UnitaryBlockDatum.coordinateBlock,UnitaryBlockDatum.dual]

theorem reverseRows_inverse (p q : ℕ) : (reverseRows p q)⁻¹ = reverseRows p q := by
  apply Equiv.ext
  intro i
  apply (reverseRows p q).injective
  exact ((reverseRows p q).apply_symm_apply i).trans (reverseRows_twice i).symm

theorem reverseRows_square (p q : ℕ) :
    (reverseRows p q).permMatrix ℂ * (reverseRows p q).permMatrix ℂ = 1 := by
  have he : reverseRows p q * reverseRows p q = 1 :=
    Equiv.ext fun i ↦ reverseRows_twice i
  rw [← Matrix.permMatrix_mul,he,Matrix.permMatrix_one]

def flagElement (p q : ℕ) : Matrix.GeneralLinearGroup (Fin (p+q)) ℂ where
  val := (reverseRows p q).permMatrix ℂ
  inv := (reverseRows p q).permMatrix ℂ
  val_inv := reverseRows_square p q
  inv_val := reverseRows_square p q

theorem flagElement_rows (p q : ℕ) :
    unitaryBlockDiagonal (flagReversal p).val (flagReversal q).val =
      (flagElement p q).val := by
  ext i j
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective j
  simp only [unitaryBlockDiagonal,flagReversal,flagElement,Matrix.submatrix_apply,
    Equiv.symm_apply_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply,reverseRows_sum,Option.mem_def,Option.some.injEq,
    finSumFinEquiv.injective.eq_iff]
  cases x <;> cases y <;> simp [Equiv.Perm.permMatrix]

theorem flagElement_star (p q : ℕ) : (flagElement p q).val.conjTranspose =
    (flagElement p q).val := by
  change ((reverseRows p q).permMatrix ℂ).conjTranspose = (reverseRows p q).permMatrix ℂ
  rw [Matrix.conjTranspose_permMatrix,reverseRows_inverse]

theorem flagElement_mul {n : Type*} (T : Matrix (Fin (p+q)) n ℂ) (i : Fin (p+q)) (j : n) :
    ((flagElement p q).val * T) i j = T (reverseRows p q i) j := by
  change (((reverseRows p q).toPEquiv.toMatrix : UnitaryMatrixLie p q) * T) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem flagElement_both (T : UnitaryMatrixLie p q) (i j : Fin (p+q)) :
    ((flagElement p q).val * T * (flagElement p q).val) i j =
      T (reverseRows p q i) (reverseRows p q j) := by
  change (((reverseRows p q).toPEquiv.toMatrix : UnitaryMatrixLie p q) * T * ((reverseRows p q).toPEquiv.toMatrix : UnitaryMatrixLie p q)) i j = _
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  change T (reverseRows p q i) ((reverseRows p q)⁻¹ j) = _
  rw [reverseRows_inverse]

end ClassicalFPP.UnitaryCompactCoordinates
