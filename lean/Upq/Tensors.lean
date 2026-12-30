import Upq.DoubleOrbit

/-! # The two defining factors of Lemma 2.1 -/

noncomputable section
open Finset
namespace Upq
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Sum of a sesquilinear form over a finite family of coordinates. -/
def Sesqui.diagonal (H : Sesqui V) (ι : Type*) [Fintype ι] : Sesqui (ι → V) :=
  ∑ i : ι, (H.comp (LinearMap.proj i)).compl₂ (LinearMap.proj i)

@[simp] theorem Sesqui.diagonal_apply (H : Sesqui V) [Fintype ι] (x y : ι → V) :
    H.diagonal ι x y = ∑ i, H (x i) (y i) := by
  rw [diagonal,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

theorem Sesqui.diagonal_symm (H : Sesqui V) [Fintype ι] (hH : H.IsSymm) :
    (H.diagonal ι).IsSymm := by
  constructor
  intro x y
  rw [Sesqui.diagonal_apply, map_sum, Sesqui.diagonal_apply]
  exact sum_congr rfl fun i _ ↦ hH.eq (x i) (y i)

namespace TensorPair

/-- Coordinates on C* ⊗ C ⊗ V. The first index is dual. -/
abbrev Space (ι V : Type*) := ι → ι → V

variable [Fintype ι] (E : ι → ι → Module.End ℂ V) (J : ι → ℂ)

def left : Module.End ℂ (Space ι V) where
  toFun x i j := ∑ k, E i k (x k j)
  map_add' := by intro x y; ext i j; simp [sum_add_distrib]
  map_smul' := by intro c x; ext i j; simp [smul_sum]

def right : Module.End ℂ (Space ι V) where
  toFun x i j := ∑ k, E k j (x i k)
  map_add' := by intro x y; ext i j; simp [sum_add_distrib]
  map_smul' := by intro c x; ext i j; simp [smul_sum]

def signLeft (J : ι → ℂ) : Module.End ℂ (Space ι V) where
  toFun x i j := J i • x i j
  map_add' := by intro x y; ext i j; simp [smul_add]
  map_smul' := by intro c x; ext i j; simp [smul_comm (J i) c]

def signRight (J : ι → ℂ) : Module.End ℂ (Space ι V) where
  toFun x i j := J j • x i j
  map_add' := by intro x y; ext i j; simp [smul_add]
  map_smul' := by intro c x; ext i j; simp [smul_comm (J j) c]

variable [DecidableEq ι]

/-- Contraction followed by insertion of the identity tensor. -/
def contract : Module.End ℂ (Space ι V) where
  toFun x i j := if i = j then ∑ k, x k k else 0
  map_add' := by intro x y; ext i j; by_cases h : i = j <;> simp [h, sum_add_distrib]
  map_smul' := by intro c x; ext i j; by_cases h : i = j <;> simp [h, smul_sum]

omit [DecidableEq ι] in
@[simp] theorem left_apply (x : Space ι V) (i j) : left E x i j = ∑ k, E i k (x k j) := rfl
omit [DecidableEq ι] in
@[simp] theorem right_apply (x : Space ι V) (i j) : right E x i j = ∑ k, E k j (x i k) := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem signLeft_apply (x : Space ι V) (i j) : signLeft J x i j = J i • x i j := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem signRight_apply (x : Space ι V) (i j) : signRight J x i j = J j • x i j := rfl
@[simp] theorem contract_apply (x : Space ι V) (i j) :
    contract x i j = if i = j then ∑ k, x k k else 0 := rfl

/-- The bracket relation for an arbitrary representation of the matrix units. -/
def MatrixUnits : Prop := ∀ i k l j x, E i k (E l j x) - E l j (E i k x) =
  (if k = l then E i j x else 0) - (if i = j then E l k x else 0)

/-- The commutator identity of (3). -/
theorem commutator (hE : MatrixUnits E) (x : Space ι V) :
    left E (right E x) - right E (left E x) = left E (contract x) - contract (left E x) := by
  ext i j
  simp only [Pi.sub_apply, left_apply, right_apply, map_sum, contract_apply]
  rw [sum_comm (f := fun l k ↦ E l j (E i k (x k l))), ← sum_sub_distrib]
  unfold MatrixUnits at hE
  simp_rw [← sum_sub_distrib, hE]
  simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_ite_irrel, sum_const_zero,
    apply_ite (E i _), map_zero]
  rw [sum_comm (f := fun k l ↦ E l k (x k l))]
  simp [map_sum]

theorem commute_tensors (hE : MatrixUnits E) (x : Space ι V)
    (hx : contract x = 0) (hy : contract (left E x) = 0) :
    left E (right E x) = right E (left E x) := by
  apply sub_eq_zero.mp
  rw [commutator E hE, hx, hy, map_zero, sub_zero]

omit [DecidableEq ι] in
theorem commute_signLeft (x : Space ι V) :
    signLeft J (right E x) = right E (signLeft J x) := by
  ext i j
  simp [smul_sum]

omit [DecidableEq ι] in
theorem commute_signRight (x : Space ι V) :
    left E (signRight J x) = signRight J (left E x) := by
  ext i j
  simp [smul_sum]

omit [Fintype ι] [DecidableEq ι] in
theorem commute_signs (x : Space ι V) :
    signLeft J (signRight J x) = signRight J (signLeft J x) := by
  ext i j
  exact smul_comm (J i) (J j) _

end TensorPair
end Upq
