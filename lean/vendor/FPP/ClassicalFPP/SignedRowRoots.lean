import ClassicalFPP.PairedRowCoordinates
import Mathlib.LinearAlgebra.Basis.SMul

/-! Changing signs of paired coordinates preserves the orthogonal roots
and permits each basis vector to have nonnegative height. -/
noncomputable section
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def compactRowSignMap {E I : Type*} (s : I → Bool) : CompactRowIndex E I → CompactRowIndex E I
  | .inl e => .inl e
  | .inr (.inl i) => if s i then .inr (.inr i) else .inr (.inl i)
  | .inr (.inr i) => if s i then .inr (.inl i) else .inr (.inr i)

theorem compactRowSignMap_involutive {E I : Type*} (s : I → Bool) :
    Function.Involutive (compactRowSignMap (E := E) s) := by
  rintro (e | i | i)
  · rfl
  all_goals cases hs : s i <;> simp [compactRowSignMap, hs]

def compactRowSignEquiv {E I : Type*} (s : I → Bool) : CompactRowIndex E I ≃ CompactRowIndex E I where
  toFun := compactRowSignMap s
  invFun := compactRowSignMap s
  left_inv := compactRowSignMap_involutive s
  right_inv := compactRowSignMap_involutive s

theorem compactRowCoordinateRoots_signed {E I V : Type*} [AddCommGroup V]
    (s : I → Bool) (v : I → V) :
    compactRowCoordinateRoots E (fun i ↦ if s i then -v i else v i) = compactRowCoordinateRoots E v := by
  rw [← compactRow_matrix_root_differences (fun i ↦ if s i then -v i else v i),
    ← compactRow_matrix_root_differences v]
  apply pairedWeightDifferences_reindex (compactRowOpposite E I) (compactRowOpposite E I)
    (compactRowSignEquiv s)
  · rintro (e | i | i)
    · rfl
    all_goals cases hs : s i <;> simp [compactRowSignEquiv, compactRowSignMap, compactRowOpposite, hs]
  · rintro (e | i | i)
    · rfl
    all_goals cases hs : s i <;> simp [compactRowSignEquiv, compactRowSignMap, compactRowCartanWeight, hs]

section Heights
variable {E I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (e : Basis I ℂ V) (η : V →+ ℝ)

def nonnegativeHeightBasis : Basis I ℂ V :=
  e.unitsSMul (fun i ↦ if η (e i) < 0 then (-1 : ℂˣ) else 1)

theorem nonnegativeHeightBasis_apply (i : I) :
    nonnegativeHeightBasis e η i = if η (e i) < 0 then -e i else e i := by
  by_cases hi : η (e i) < 0 <;>
    simp [nonnegativeHeightBasis, Basis.unitsSMul_apply, hi, Units.smul_def]

theorem nonnegativeHeightBasis_height (i : I) :
    η (nonnegativeHeightBasis e η i) = |η (e i)| := by
  rw [nonnegativeHeightBasis_apply]
  by_cases hi : η (e i) < 0
  · simp only [if_pos hi, map_neg, abs_of_neg hi]
  · simp only [if_neg hi, abs_of_nonneg (le_of_not_gt hi)]

theorem nonnegativeHeightBasis_roots (E : Type*) :
    compactRowCoordinateRoots E (nonnegativeHeightBasis e η) = compactRowCoordinateRoots E e := by
  have hb : (nonnegativeHeightBasis e η : I → V) =
      (fun i ↦ if decide (η (e i) < 0) then -e i else e i) := by
    funext i
    rw [nonnegativeHeightBasis_apply]
    by_cases hi : η (e i) < 0 <;> simp [hi]
  rw [hb]
  exact compactRowCoordinateRoots_signed (fun i ↦ decide (η (e i) < 0)) e

theorem basis_pair_sum_ne_zero (i j : I) (hij : i ≠ j) : e i + e j ≠ 0 := by
  intro he
  simpa [hij, hij.symm] using congrArg (fun v : V ↦ e.repr v i) he

end Heights
end ClassicalFPP.SectionSix
