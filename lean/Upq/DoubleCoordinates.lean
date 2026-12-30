import Upq.AngularSides
import Upq.TwoColumns
import Upq.RadialBlocks

/-! # The coordinate decomposition of the two columns -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Sides n a b) (P : Fin a → Module.End ℂ E) (T : Fin b → Module.End ℂ E)

def projections (j : Fin n) : Module.End ℂ (Double E) :=
  Sum.elim (fun i ↦ column (P i ∘ₗ Interlacing.first) 0) (fun k ↦ column 0 (T k ∘ₗ last)) (S.idx.symm j)

@[simp] theorem first_left (i) (x : Double E) :
    Interlacing.first (S.projections P T (S.left i) x) = P i (Interlacing.first x) := by
  simp [projections,left]
@[simp] theorem last_left (i) (x : Double E) :
    last (S.projections P T (S.left i) x) = 0 := by
  simp [projections,left]
@[simp] theorem first_right (k) (x : Double E) :
    Interlacing.first (S.projections P T (S.right k) x) = 0 := by
  simp [projections,right]
@[simp] theorem last_right (k) (x : Double E) :
    last (S.projections P T (S.right k) x) = T k (last x) := by
  simp [projections,right]

variable {P T}
theorem coordinates (hp : Resolution P) (ht : Resolution T) :
    Resolution (S.projections P T) := by
  constructor
  · intro x
    rw [S.sum]
    apply double_ext <;> simp [map_sum,hp.total,ht.total]
  · intro i j h x
    rcases S.cases i with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases S.cases j with ⟨v,rfl⟩|⟨v,rfl⟩
    · have hn : u ≠ v := fun e ↦ h (congrArg _ e)
      apply double_ext <;> simp [hp.disjoint hn]
    · apply double_ext <;> simp
    · apply double_ext <;> simp
    · have hn : u ≠ v := fun e ↦ h (congrArg _ e)
      apply double_ext <;> simp [ht.disjoint hn]

/-- Diagonal and vanishing conditions for a matrix of four blocks. -/
theorem blocks {A : Order n} {F : Module.End ℂ (Double E)} {d : Fin n → ℝ}
    {B C : Module.End ℂ E}
    (hl : (S.L A).BlockUpper P B (d ∘ S.left))
    (hr : (S.R A).BlockUpper T C (d ∘ S.right))
    (h₁ : ∀ x, last x = 0 → Interlacing.first (F x) = B (Interlacing.first x))
    (h₂ : ∀ x, Interlacing.first x = 0 → last (F x) = C (last x))
    (h₃ : ∀ i k, A.earlier (S.left i) (S.right k) → ∀ x,
      T k (last (F (S.projections P T (S.left i) x))) = 0)
    (h₄ : ∀ i k, A.earlier (S.right k) (S.left i) → ∀ x,
      P i (Interlacing.first (F (S.projections P T (S.right k) x))) = 0) :
    A.BlockUpper (S.projections P T) F d := by
  constructor
  · intro j x
    rcases S.cases j with ⟨i,rfl⟩|⟨k,rfl⟩
    · apply double_ext
      · rw [first_left,h₁ _ (S.last_left _ _ _ _),first_left,hl.diag,map_smul,first_left]
        rfl
      · simp
    · apply double_ext
      · simp
      · rw [last_right,h₂ _ (S.first_right _ _ _ _),last_right,hr.diag,map_smul,last_right]
        rfl
  · intro i j h x
    rcases S.cases i with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases S.cases j with ⟨v,rfl⟩|⟨v,rfl⟩
    · apply double_ext
      · rw [first_left,h₁ _ (S.last_left _ _ _ _),first_left,hl.zero ((S.L_earlier A _ _).mpr h),
          map_zero]
      · simp
    · apply double_ext
      · simp
      · rw [last_right,h₃ u v h,map_zero]
    · apply double_ext
      · rw [first_left,h₄ v u h,map_zero]
      · simp
    · apply double_ext
      · simp
      · rw [last_right,h₂ _ (S.first_right _ _ _ _),last_right,hr.zero ((S.R_earlier A _ _).mpr h),
          map_zero]

end Upq.Angular.Sides
