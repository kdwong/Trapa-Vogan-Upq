import ClassicalFPP.SectionFourMatrixOpposite
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSingularVectors

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

def matrixPositiveSimple (a : Fin n) : matrixUpperStrictLie (n + 1) :=
  ⟨Matrix.single a.castSucc a.succ 1, (matrixUpperStrictLie_mem_iff (n + 1) _).mpr (by
    intro i j hji
    rw [Matrix.single_apply]
    apply if_neg
    rintro ⟨rfl, rfl⟩
    exact (not_le_of_gt a.castSucc_lt_succ) hji)⟩

def matrixNegativeSimple (a : Fin n) : matrixLowerStrictLie (n + 1) :=
  ⟨Matrix.single a.succ a.castSucc 1, by
    intro i j hij
    rw [Matrix.single_apply]
    apply if_neg
    rintro ⟨rfl, rfl⟩
    exact (not_le_of_gt a.castSucc_lt_succ) hij⟩

/-- The positive subspace with the chosen simple-root coefficient zero. -/
def matrixUpperExceptSimple (a : Fin n) : Submodule ℂ M where
  carrier := {X | X ∈ matrixUpperStrictLie (n + 1) ∧ X a.castSucc a.succ = 0}
  zero_mem' := ⟨(matrixUpperStrictLie (n + 1)).zero_mem, rfl⟩
  add_mem' := by
    intro X Y hX hY
    exact ⟨(matrixUpperStrictLie (n + 1)).add_mem hX.1 hY.1,
      by change X a.castSucc a.succ + Y a.castSucc a.succ = 0; rw [hX.2, hY.2, add_zero]⟩
  smul_mem' := by
    intro c X hX
    exact ⟨(matrixUpperStrictLie (n + 1)).smul_mem c hX.1,
      by change c * X a.castSucc a.succ = 0; rw [hX.2, mul_zero]⟩

theorem matrixUpperExceptSimple_le (a : Fin n) :
    matrixUpperExceptSimple n a ≤ (matrixUpperStrictLie (n + 1)).toSubmodule :=
  fun _ h ↦ h.1

theorem matrixUpperExceptSimple_span (a : Fin n) :
    (matrixUpperStrictLie (n + 1)).toSubmodule ≤
      ℂ ∙ (matrixPositiveSimple n a : M) ⊔ matrixUpperExceptSimple n a := by
  intro X hX
  let c := X a.castSucc a.succ
  let E : M := matrixPositiveSimple n a
  refine Submodule.mem_sup.mpr ⟨c • E,
    Submodule.smul_mem _ c (Submodule.mem_span_singleton_self E), X - c • E, ?_, by abel⟩
  constructor
  · exact (matrixUpperStrictLie (n + 1)).sub_mem hX
      ((matrixUpperStrictLie (n + 1)).smul_mem c (matrixPositiveSimple n a).property)
  · change X a.castSucc a.succ - c * E a.castSucc a.succ = 0
    simp [E, c, matrixPositiveSimple, Matrix.single_apply]

theorem matrix_lie_negativeSimple_entry (a : Fin n) (X : M) (i j : Fin (n + 1)) :
    ⁅(matrixNegativeSimple n a : M), X⁆ i j =
      (if i = a.succ then X a.castSucc j else 0) -
      (if j = a.castSucc then X i a.succ else 0) := by
  change ((Matrix.single a.succ a.castSucc (1 : ℂ) * X : M) i j) -
    ((X * Matrix.single a.succ a.castSucc (1 : ℂ) : M) i j) = _
  by_cases hi : i = a.succ <;> by_cases hj : j = a.castSucc
  · subst i; subst j; simp
  · subst i
    rw [Matrix.single_mul_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
    simp [hj]
  · subst j
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, Matrix.mul_single_apply_same]
    simp [hi]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
    simp [hi, hj]

theorem matrixUpperExceptSimple_lie (a : Fin n) (X : M)
    (hX : X ∈ matrixUpperExceptSimple n a) :
    ⁅(matrixNegativeSimple n a : M), X⁆ ∈ matrixUpperExceptSimple n a := by
  have hupper := (matrixUpperStrictLie_mem_iff (n + 1) X).mp hX.1
  constructor
  · apply (matrixUpperStrictLie_mem_iff (n + 1) _).mpr
    intro i j hji
    rw [matrix_lie_negativeSimple_entry]
    have hleft : (if i = a.succ then X a.castSucc j else 0) = 0 := by
      split_ifs with hi
      · subst i
        by_cases hj : j ≤ a.castSucc
        · exact hupper _ _ hj
        · have he : j = a.succ := by
            apply Fin.ext
            change j.val = a.val + 1
            have h₁ : j.val ≤ a.val + 1 := hji
            have h₂ : ¬j.val ≤ a.val := hj
            omega
          exact he ▸ hX.2
      · rfl
    have hright : (if j = a.castSucc then X i a.succ else 0) = 0 := by
      split_ifs with hj
      · subst j
        by_cases hi : a.succ ≤ i
        · exact hupper _ _ hi
        · have he : i = a.castSucc := by
            apply Fin.ext
            change i.val = a.val
            have h₁ : a.val ≤ i.val := hji
            have h₂ : ¬a.val + 1 ≤ i.val := hi
            omega
          exact he ▸ hX.2
      · rfl
    rw [hleft, hright, sub_self]
  · rw [matrix_lie_negativeSimple_entry]
    simp [a.castSucc_lt_succ.ne, a.castSucc_lt_succ.ne.symm]

end ClassicalFPP.SectionFour
