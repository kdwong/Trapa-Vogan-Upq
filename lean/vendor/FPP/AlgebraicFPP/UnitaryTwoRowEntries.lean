import AlgebraicFPP.UnitaryTwoRowLie
import AlgebraicFPP.UnitaryWeightHeight

/-! Coordinates of the two compact blocks and their diagonal weights. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
local notation "I" => Fin (p+q)
local notation "i₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "i₂" => (fun i : Fin q ↦ finSumFinEquiv (Sum.inr i : Fin p ⊕ Fin q))

theorem block_diagonal_split {X : M[p]} {Y : M[q]} {d : (I) → ℂ}
    (h : unitaryBlockDiagonal X Y = diagonal d) :
    X = diagonal (fun i ↦ d (i₁ i)) ∧ Y = diagonal (fun i ↦ d (i₂ i)) := by
  constructor
  · ext i j
    have e := congrArg (fun A : UnitaryMatrixLie p q ↦ A (i₁ i) (i₁ j)) h
    simpa [unitaryBlockDiagonal,Matrix.diagonal_apply] using e
  ext i j
  have e := congrArg (fun A : UnitaryMatrixLie p q ↦ A (i₂ i) (i₂ j)) h
  simpa [unitaryBlockDiagonal,Matrix.diagonal_apply] using e

theorem sum_matrix_entries (μ : UnitaryWeight p q) (d : (I) → ℂ) :
    (∑ i, μ.matrixEntry i * d i) =
      (∑ i, (μ.top i : ℂ) * d (i₁ i)) + ∑ j, (μ.bottom j : ℂ) * d (i₂ j) := by
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)),Fintype.sum_sum_type]
  simp only [UnitaryWeight.matrixEntry,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

theorem leftBlock_single (i j : Fin p) :
    leftBlock p q (single i j 1) = single (i₁ i) (i₁ j) 1 := by
  change unitaryBlockDiagonal (single i j 1) (0 : M[q]) = _
  ext a b
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective a
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective b
  cases x <;> cases y <;> simp only [unitaryBlockDiagonal,single_apply,
    Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] <;> simp [Matrix.single_apply,Matrix.diagonal_apply]

theorem rightBlock_single (i j : Fin q) :
    rightBlock p q (single i j 1) = single (i₂ i) (i₂ j) 1 := by
  change unitaryBlockDiagonal (0 : M[p]) (single i j 1) = _
  ext a b
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective a
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective b
  cases x <;> cases y <;> simp only [unitaryBlockDiagonal,single_apply,
    Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] <;> simp [Matrix.single_apply,Matrix.diagonal_apply]

theorem block_diagonal_join (a : Fin p → ℂ) (b : Fin q → ℂ) :
    unitaryBlockDiagonal (diagonal a) (diagonal b) =
      diagonal (fun i : I ↦ Sum.elim a b (finSumFinEquiv.symm i)) := by
  ext i j
  obtain ⟨x,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective i
  obtain ⟨y,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)).surjective j
  cases x <;> cases y <;> simp only [unitaryBlockDiagonal,diagonal_apply,
    Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq] <;> simp [Matrix.single_apply,Matrix.diagonal_apply]

end UnitarySection

end ClassicalFPP
