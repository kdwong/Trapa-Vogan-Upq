import Upq.TensorPolynomial
import Upq.Word

/-! # The two block actions in matrix coordinates -/

noncomputable section
namespace Upq.Invariant
open Matrix Finset
open scoped Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Expand a matrix on the support of its entries. -/
theorem span_units (G : Set (Mat α)) (A : Mat α)
    (h : ∀ i j, A i j ≠ 0 → single i j 1 ∈ G) :
    A ∈ Submodule.span ℂ (insert 1 G) := by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hz : A i j = 0
  · simp [hz]
  have hm : single i j 1 ∈ Submodule.span ℂ (insert 1 G) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (h i j hz))
  simpa using Submodule.smul_mem _ (A i j) hm

end Upq.Invariant
namespace Upq.Kernel
open Matrix
open scoped Matrix
variable {p q : ℕ}

def unitBlocks (p q : ℕ) : Set (Mat p q) :=
  {E | ∃ i j, sign i = sign j ∧ E = single i j 1}

theorem block_adj (E : Mat p q) (h : E ∈ unitBlocks p q) : Eᴴ ∈ unitBlocks p q := by
  obtain ⟨i,j,he,rfl⟩ := h
  exact ⟨j,i,he.symm,by simp⟩

theorem block_central :
    Invariant.central {1,J p q} ≤ Submodule.span ℂ (insert 1 (unitBlocks p q)) := by
  intro A ha
  refine Invariant.span_units _ A fun i j hn ↦ ⟨i,j,?_,rfl⟩
  have he := congrArg (fun M : Mat p q ↦ M i j) (ha (J p q) (by simp))
  simp only [J,diagonal_mul,mul_diagonal] at he
  exact mul_right_cancel₀ hn (he.trans (mul_comm _ _))

theorem closed_sign : Invariant.Closed {1,J p q} where
  one := by simp
  mul := by
    have e : J p q * J p q = 1 := by
      rw [J,diagonal_mul_diagonal,← diagonal_one]
      congr 1
      funext i
      cases i <;> simp [sign]
    rintro A (rfl|ha) B (rfl|hb) <;> simp_all
  adj := by
    have e : (J p q)ᴴ = J p q := by
      ext i j
      by_cases h : i = j
      · subst i; cases j <;> simp [J,sign]
      simp [J,h,Ne.symm h]
    rintro A (rfl|ha) <;> simp_all

end Upq.Kernel
