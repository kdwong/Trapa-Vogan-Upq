import AlgebraicFPP.UnitaryRectangularSpace
import AlgebraicFPP.Symplectic.FibreMatrices
import ClassicalFPP.UnitaryMatrixCoordinates

/-! Restriction and extension of the compact subalgebra on a labelled summand. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

variable {p q : ℕ}

/-- The two definite subspaces of the defining Hermitian form. -/
def row (p q : ℕ) (i : Fin (p+q)) : Bool :=
  Sum.elim (fun _ : Fin p ↦ false) (fun _ : Fin q ↦ true) (finSumFinEquiv.symm i)

theorem compact_iff (X : UnitaryMatrixLie p q) :
    X ∈ compact (row p q) ↔ ∃ (U : Matrix (Fin p) (Fin p) ℂ) (V : Matrix (Fin q) (Fin q) ℂ),
      X = unitaryBlockDiagonal U V := by
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  constructor
  · intro h
    let a (i : Fin p) := e (.inl i)
    let b (i : Fin q) := e (.inr i)
    refine ⟨X.submatrix a a,X.submatrix b b,?_⟩
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    cases i <;> cases j <;>
      simp only [unitaryBlockDiagonal,Matrix.submatrix_apply,e,a,b,Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
    all_goals exact h _ _ (by simp [row])
  rintro ⟨U,V,rfl⟩ i j h
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [row,e,unitaryBlockDiagonal] at h ⊢

open PolarRestriction

variable {w : I → ℝ} {x : ℝ} (e : J ≃ {i // w i = x})

/-- The row decomposition restricts to each labelled eigenspace. -/
theorem restrict_compact {X : M} (h : X ∈ compact s) :
    Fibre.restrict e X ∈ compact (fun j ↦ s (e j).val) :=
  fun i j hij ↦ h _ _ hij

theorem extend_compact {Y : Matrix J J ℂ} (h : Y ∈ compact (fun j ↦ s (e j).val)) :
    Fibre.extend e Y ∈ compact s := by
  intro i j hij
  by_cases hi : w i = x
  · by_cases hj : w j = x
    · have hz := h (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩) (by simpa only [Equiv.apply_symm_apply] using hij)
      simp [Fibre.extend,hi,hj,hz]
    exact (Fibre.extend_inside e Y).2 j hj i
  exact (Fibre.extend_inside e Y).1 i hi j

end UnitarySection

end ClassicalFPP
