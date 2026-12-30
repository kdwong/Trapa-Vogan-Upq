import Upq.Units

/-! # The compact action on the two defining factors

The elementary matrices act contragrediently on the first index and by
the defining action on the second index. -/

noncomputable section
open Finset
namespace Upq
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev Operators (ι V : Type*) [AddCommGroup V] [Module ℂ V] :=
  ι → ι → Module.End ℂ V

namespace TensorPair
variable [DecidableEq ι] (E : Operators ι V)

def dual : Operators ι (ι → V) := fun a b ↦
  { toFun := fun x i ↦ E a b (x i) - if i = b then x a else 0
    map_add' := by
      intro x y
      ext i
      by_cases h : i = b <;> simp [h, add_sub_add_comm]
    map_smul' := by
      intro c x
      ext i
      by_cases h : i = b <;> simp [h, smul_sub] }

def defining : Operators ι (ι → V) := fun a b ↦
  { toFun := fun x j ↦ E a b (x j) + if j = a then x b else 0
    map_add' := by
      intro x y
      ext j
      by_cases h : j = a <;> simp [h, add_add_add_comm]
    map_smul' := by
      intro c x
      ext j
      by_cases h : j = a <;> simp [h, smul_add] }

@[simp] theorem dual_apply (a b : ι) (x : ι → V) (i) :
    dual E a b x i = E a b (x i) - if i = b then x a else 0 := rfl

@[simp] theorem defining_apply (a b : ι) (x : ι → V) (j) :
    defining E a b x j = E a b (x j) + if j = a then x b else 0 := rfl

def coupled : Operators ι (Space ι V) := dual (defining E)

theorem coupled_apply (a b : ι) (x : Space ι V) (i j) :
    coupled E a b x i j =
      E a b (x i j) + (if j = a then x i b else 0) - (if i = b then x a j else 0) := by
  by_cases h : i = b <;> simp [coupled,h]

def transpose : Space ι V ≃ₗ[ℂ] Space ι V where
  toFun x i j := x j i
  invFun x i j := x j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] in
@[simp] theorem transpose_apply (x : Space ι V) (i j) : transpose x i j = x j i := rfl

theorem transpose_coupled (a b : ι) (x : Space ι V) :
    transpose (coupled E a b x) = defining (dual E) a b (transpose x) := by
  ext j i
  by_cases h : j = a <;> simp [coupled_apply, h, sub_add_eq_add_sub]

variable [Fintype ι]

/-- Matrix of operators acting on the dual defining representation. -/
def dualMatrix : Module.End ℂ (ι → V) where
  toFun x i := ∑ k, E i k (x k)
  map_add' := by intro x y; ext; simp [sum_add_distrib]
  map_smul' := by intro c x; ext; simp [smul_sum]

def definingMatrix : Module.End ℂ (ι → V) where
  toFun x i := ∑ k, E k i (x k)
  map_add' := by intro x y; ext; simp [sum_add_distrib]
  map_smul' := by intro c x; ext; simp [smul_sum]

def signMap (J : ι → ℂ) : Module.End ℂ (ι → V) where
  toFun x i := J i • x i
  map_add' := by intro x y; ext i; simp [smul_add]
  map_smul' := by intro c x; ext i; simp [smul_comm (J i) c]

omit [DecidableEq ι] in
@[simp] theorem dualMatrix_apply (x : ι → V) (i) : dualMatrix E x i = ∑ k, E i k (x k) := rfl

omit [DecidableEq ι] in
@[simp] theorem definingMatrix_apply (x : ι → V) (i) :
    definingMatrix E x i = ∑ k, E k i (x k) := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem signMap_apply (J : ι → ℂ) (x : ι → V) (i) : signMap J x i = J i • x i := rfl

theorem equivariant_dual (hE : MatrixUnits E) (a b : ι) (x : ι → V) :
    dualMatrix E (dual E a b x) = dual E a b (dualMatrix E x) := by
  ext i
  simp only [dualMatrix_apply, dual_apply, map_sum, map_sub, apply_ite (E i _), map_zero,
    sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  have h := sum_congr (s₁ := univ) rfl (fun k _ ↦ hE i k a b (x k))
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero] at h
  exact sub_eq_sub_iff_sub_eq_sub.mp h

theorem equivariant_defining (hE : MatrixUnits E) (a b : ι) (x : ι → V) :
    definingMatrix E (defining E a b x) = defining E a b (definingMatrix E x) := by
  ext i
  simp only [definingMatrix_apply, defining_apply, map_sum, map_add, apply_ite (E _ i),
    map_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have h := sum_congr (s₁ := univ) rfl (fun k _ ↦ hE k i a b (x k))
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero] at h
  exact sub_eq_sub_iff_add_eq_add.mp (sub_eq_sub_iff_sub_eq_sub.mp h)

omit [Fintype ι] in
theorem equivariant_sign_dual (J : ι → ℂ) {a b : ι} (h : J a = J b) (x : ι → V) :
    signMap J (dual E a b x) = dual E a b (signMap J x) := by
  ext i
  by_cases hi : i = b <;> simp [hi, h, smul_sub]

omit [Fintype ι] in
theorem equivariant_sign_defining (J : ι → ℂ) {a b : ι} (h : J a = J b) (x : ι → V) :
    signMap J (defining E a b x) = defining E a b (signMap J x) := by
  ext i
  by_cases hi : i = a <;> simp [hi, h, smul_add]

/-- The trace is equivariant before the identity tensor is inserted. -/
theorem trace_coupled (a b : ι) (x : Space ι V) :
    ∑ i, coupled E a b x i i = E a b (∑ i, x i i) := by
  simp [coupled_apply, sum_sub_distrib, sum_add_distrib]

end TensorPair
end Upq
