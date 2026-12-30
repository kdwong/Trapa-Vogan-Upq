import ClassicalFPP.UnitaryMatrixCoordinates
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fin.Rev

/-! Reversal of the standard flags and of their diagonal characters. -/

noncomputable section

open scoped ComplexConjugate BigOperators
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ClassicalFPP.UnitaryCompactCoordinates

variable {n : ℕ}

private theorem reversal_mul (m : ℕ) :
    (@Fin.revPerm m).permMatrix ℂ * (@Fin.revPerm m).permMatrix ℂ = 1 := by
  have h : @Fin.revPerm m * @Fin.revPerm m = 1 := by
    apply Equiv.ext
    intro i
    exact Fin.rev_rev i
  rw [← Matrix.permMatrix_mul, h, Matrix.permMatrix_one]

def flagReversal (m : ℕ) : Matrix.GeneralLinearGroup (Fin m) ℂ where
  val := (@Fin.revPerm m).permMatrix ℂ
  inv := (@Fin.revPerm m).permMatrix ℂ
  val_inv := reversal_mul m
  inv_val := reversal_mul m

variable {M N : Matrix.GeneralLinearGroup (Fin n) ℂ}
  (h : N.val = M.val.conjTranspose)

include h in
private theorem reversed_entry (i j : Fin n) :
    ((flagReversal n)⁻¹ * N * flagReversal n).val i j = conj (M.val j.rev i.rev) := by
  change (((@Fin.revPerm n).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ) * N.val *
    ((@Fin.revPerm n).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℂ)) i j = _
  rw [h, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

def reversedDiagonal (t : Fin n → ℂˣ) (i : Fin n) : ℂˣ :=
  Units.map (starRingEnd ℂ).toMonoidHom (t i.rev)

include h in
theorem reverse_diagonal {t : Fin n → ℂˣ} (hd : M.val = Matrix.diagonal (fun i ↦ (t i : ℂ))) :
    ((flagReversal n)⁻¹ * N * flagReversal n).val =
      Matrix.diagonal (fun i ↦ (reversedDiagonal t i : ℂ)) := by
  ext i j
  rw [reversed_entry h, hd]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rfl
  rw [Matrix.diagonal_apply_ne _ (Fin.rev_injective.ne (Ne.symm hij)), Matrix.diagonal_apply_ne _ hij,
    map_zero]

include h in
theorem reverse_unipotent (hu : IsUpperUnipotent M) :
    IsUpperUnipotent ((flagReversal n)⁻¹ * N * flagReversal n) := by
  constructor
  · intro i
    rw [reversed_entry h, hu.1, map_one]
  intro i j hij
  rw [reversed_entry h, hu.2 _ _ (Fin.rev_lt_rev.mpr hij), map_zero]

theorem reversed_character_cancel (t : Fin n → ℂˣ) (a : Fin n → ℤ) :
    (∏ i, (t i : ℂ) ^ (-a i.rev)) *
      conj (∏ i, (reversedDiagonal t i : ℂ) ^ a i) = 1 := by
  rw [map_prod, ← Equiv.prod_comp (@Fin.revPerm n)
    (fun i ↦ conj ((reversedDiagonal t i : ℂ) ^ a i)), ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi : conj (reversedDiagonal t (Fin.revPerm i) : ℂ) = (t i : ℂ) := by
    change conj (conj (t i.rev.rev : ℂ)) = _
    rw [Fin.rev_rev, Complex.conj_conj]
  rw [map_zpow₀, hi, Fin.revPerm_apply, zpow_neg,
    inv_mul_cancel₀ (zpow_ne_zero _ (t i).ne_zero)]

end ClassicalFPP.UnitaryCompactCoordinates
