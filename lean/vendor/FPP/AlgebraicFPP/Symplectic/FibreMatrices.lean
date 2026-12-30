import AlgebraicFPP.Symplectic.FibreProduct
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Data.Complex.Basic

/-! The restriction to a block and the inclusion by zero outside the block. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [Fintype J] {w : I → ℝ} {x : ℝ}
  (e : J ≃ {i // w i = x})
local notation "A" => Matrix I I ℂ
local notation "B" => Matrix J J ℂ

def Supported (w : I → ℝ) (U : A) : Prop := ∀ i j, w i ≠ w j → U i j = 0

def Inside (w : I → ℝ) (x : ℝ) (U : A) : Prop :=
  (∀ i, w i ≠ x → ∀ j, U i j = 0) ∧ (∀ j, w j ≠ x → ∀ i, U i j = 0)

theorem Inside.supported {U : A} (h : Inside w x U) : Supported w U := by
  intro i j hij
  by_cases hi : w i = x
  · exact h.2 j (fun hj ↦ hij (hi.trans hj.symm)) i
  exact h.1 i hi j

theorem Inside.mul {U V : A} (hU : Inside w x U) (hV : Inside w x V) :
    Inside w x (U * V) := by
  constructor
  · intro i hi j
    simp [Matrix.mul_apply,hU.1 i hi]
  · intro j hj i
    simp [Matrix.mul_apply,hV.2 j hj]

def restrict (U : A) : B := U.submatrix (fun i ↦ (e i).val) (fun j ↦ (e j).val)

theorem restrict_mul (U V : A) (hu : Supported w U) :
    restrict e (U * V) = restrict e U * restrict e V := by
  change ((U * V).submatrix (fun i : {i // w i = x} ↦ i.val)
      (fun j : {j // w j = x} ↦ j.val)).submatrix e e = _
  rw [splitFibre_submatrix_mul w x U V hu,← Matrix.submatrix_mul_equiv _ _ _ e]
  rfl

def extend (V : B) : A := Matrix.of fun i j ↦
  if hi : w i = x then if hj : w j = x then V (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)
  else 0 else 0

theorem extend_inside (V : B) : Inside w x (extend e V) := by
  constructor
  · intro i hi j
    simp [extend,hi]
  · intro j hj i
    simp [extend,hj]

theorem restrict_extend (V : B) : restrict e (extend e V) = V := by
  ext i j
  simp [restrict,extend,(e i).property,(e j).property]

theorem restrict_injective {U V : A} (hu : Inside w x U) (hv : Inside w x V)
    (h : restrict e U = restrict e V) : U = V := by
  ext i j
  by_cases hi : w i = x
  · by_cases hj : w j = x
    · have he := congrArg (fun M : B ↦ M (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)) h
      simpa [restrict] using he
    rw [hu.2 j hj,hv.2 j hj]
  rw [hu.1 i hi,hv.1 i hi]

theorem extend_mul (U V : B) : extend e (U * V) = extend e U * extend e V := by
  apply restrict_injective e (extend_inside e _) ((extend_inside e U).mul (extend_inside e V))
  rw [restrict_mul e _ _ (extend_inside e U).supported,restrict_extend,restrict_extend,
    restrict_extend]

def includeMatrix : B →ₗ⁅ℂ⁆ A where
  toFun := extend e
  map_add' U V := by
    ext i j
    by_cases hi : w i = x <;> by_cases hj : w j = x <;> simp [extend,hi,hj]
  map_smul' c U := by
    ext i j
    by_cases hi : w i = x <;> by_cases hj : w j = x <;> simp [extend,hi,hj]
  map_lie' {U V} := by
    rw [Ring.lie_def,Ring.lie_def,← extend_mul,← extend_mul]
    ext i j
    by_cases hi : w i = x <;> by_cases hj : w j = x <;> simp [extend,hi,hj]

theorem extend_single [DecidableEq I] [DecidableEq J] (i j : J) :
    extend e (single i j 1) = single (e i).val (e j).val 1 := by
  have h : Inside w x (single (e i).val (e j).val 1) := by
    constructor
    · intro k hk l
      have hne : (e i).val ≠ k := fun ht ↦ hk (ht ▸ (e i).property)
      simp [single_apply,hne,hne.symm]
    · intro l hl k
      have hne : (e j).val ≠ l := fun ht ↦ hl (ht ▸ (e j).property)
      simp [single_apply,hne,hne.symm]
  apply restrict_injective e (extend_inside e _) h
  rw [restrict_extend]
  have he (i k : J) : (e i).val = (e k).val ↔ i = k :=
    ⟨fun h ↦ e.injective (Subtype.ext h),by rintro rfl; rfl⟩
  ext k l
  simp only [restrict,submatrix_apply,single_apply,he]

end ClassicalFPP.PolarRestriction.Fibre
