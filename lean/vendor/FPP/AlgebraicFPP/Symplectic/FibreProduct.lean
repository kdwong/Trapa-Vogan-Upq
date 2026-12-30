import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Restriction of matrices to the eigenspaces of a diagonal element. -/

noncomputable section
open Matrix
namespace ClassicalFPP.SectionFour

section MatrixRestriction

variable {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S]

/-- Matrices supported on equal split weights multiply on each split
eigenspace by ordinary multiplication of the restricted matrices. -/
theorem splitFibre_submatrix_mul_of_row_support (w : I → ℝ) (a : ℝ) (X Y : Matrix I I S)
    (hX : ∀ i, w i = a → ∀ j, w j ≠ a → X i j = 0) :
    (X * Y).submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) =
      X.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) *
        Y.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) := by
  classical
  ext i j
  change ∑ k, X i.val k * Y k j.val = ∑ k : {k // w k = a}, X i.val k.val * Y k.val j.val
  let U := Finset.univ.filter (fun k ↦ w k = a)
  have hU (k : I) : k ∈ U ↔ w k = a := by simp [U]
  calc
    (∑ k, X i.val k * Y k j.val) = ∑ k ∈ U, X i.val k * Y k j.val := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hk
      rw [hX i.val i.property k (fun he ↦ hk ((hU k).mpr he)), zero_mul]
    _ = ∑ k : {k // w k = a}, X i.val k.val * Y k.val j.val :=
      Finset.sum_subtype U hU (fun k ↦ X i.val k * Y k j.val)

theorem splitFibre_submatrix_mul (w : I → ℝ) (a : ℝ) (X Y : Matrix I I S)
    (hX : ∀ i j, w i ≠ w j → X i j = 0) :
    (X * Y).submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) =
      X.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) *
        Y.submatrix (fun i : {i // w i = a} ↦ i.val) (fun i : {i // w i = a} ↦ i.val) :=
  splitFibre_submatrix_mul_of_row_support w a X Y
    (fun i hi j hj ↦ hX i j (fun h ↦ hj (h.symm.trans hi)))

end MatrixRestriction

end ClassicalFPP.SectionFour
