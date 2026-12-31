import Upq.InvariantTensorEntries

/-! # The commutant of the separate actions on tensor factors -/

noncomputable section
namespace Upq.Invariant
open Matrix Finset Function
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The matrix units in the tensor product basis are pure tensors. -/
theorem box_span (M : Mat (ι → α)) :
    M ∈ Submodule.span ℂ (Set.range (box (ι := ι) (α := α))) := by
  rw [matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun y _ ↦ ?_
  have he : box (fun i ↦ single (x i) (y i) (1 : ℂ)) = single x y 1 := by
    ext v w
    simp only [box_apply, single_apply, Fintype.prod_ite_zero, prod_const_one, forall_and,
      funext_iff]
  have h := Submodule.smul_mem (Submodule.span ℂ (Set.range box)) (M x y)
    (Submodule.subset_span (Set.mem_range_self (f := box) (fun i ↦ single (x i) (y i) (1 : ℂ))))
  rwa [he,smul_single,smul_eq_mul,mul_one] at h

/-- Hold all indices outside one factor fixed. -/
def slice (i : ι) (x y : ι → α) : Mat (ι → α) →ₗ[ℂ] Mat α where
  toFun M := Matrix.of fun a b ↦ M (update x i a) (update y i b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] [DecidableEq α] in
theorem slice_box (i : ι) (x y : ι → α) (A : ι → Mat α) :
    slice i x y (box A) = (∏ j ∈ univ.erase i, A j (x j) (y j)) • A i := by
  ext a b
  change box A (update x i a) (update y i b) = _
  rw [box_apply, ← mul_prod_erase _ _ (mem_univ i), update_self,update_self,
    Matrix.smul_apply,smul_eq_mul,mul_comm]
  congr 1
  exact prod_congr rfl fun j hj ↦ by simp only [update_of_ne (mem_erase.mp hj).1]

theorem slice_products (i : ι) (x y : ι → α) (B : Mat α) (M : Mat (ι → α)) :
    slice i x y (spot i B * M) = B * slice i x y M ∧
    slice i x y (M * spot i B) = slice i x y M * B := by
  have h := box_span M
  induction h using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨A,rfl⟩ := ha
    have hu (C : Mat α) : slice i x y (box (update A i C)) =
        (∏ j ∈ univ.erase i, A j (x j) (y j)) • C := by
      rw [slice_box,update_self]
      congr 1
      exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]
    rw [spot_mul,mul_spot,hu,hu,slice_box,mul_smul_comm,smul_mul_assoc]
    exact ⟨rfl,rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb =>
    simp only [mul_add,add_mul,map_add,ha.1,ha.2,hb.1,hb.2,and_self]
  | smul _ _ _ ha =>
    simp only [smul_mul_assoc,mul_smul_comm,map_smul,ha.1,ha.2,and_self]

private def onSlot (i : ι) (P : Mat α →ₗ[ℂ] Mat α) :
    Mat (ι → α) →ₗ[ℂ] Mat (ι → α) where
  toFun M := Matrix.of fun x y ↦ P (slice i x y M) (x i) (y i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Fintype α] [DecidableEq α] in
private theorem onSlot_box (i : ι) (P : Mat α →ₗ[ℂ] Mat α) (A : ι → Mat α) :
    onSlot i P (box A) = box (update A i (P (A i))) := by
  ext x y
  change P (slice i x y (box A)) (x i) (y i) = _
  rw [slice_box,map_smul,Matrix.smul_apply,box_update,smul_eq_mul,mul_comm]

def central (D : Set (Mat α)) : Submodule ℂ (Mat α) where
  carrier := {A | ∀ B ∈ D, B * A = A * B}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy B hb
    rw [mul_add,add_mul,hx B hb,hy B hb]
  smul_mem' := by
    intro c X hx B hb
    rw [mul_smul_comm,smul_mul_assoc,hx B hb]

theorem separate (D : Set (Mat α)) (M : Mat (ι → α))
    (h : ∀ i, ∀ B ∈ D, spot i B * M = M * spot i B) :
    M ∈ Submodule.span ℂ {N | ∃ A : ι → Mat α, (∀ i, A i ∈ central D) ∧ box A = N} := by
  obtain ⟨P,hp,hid,_⟩ := projection (central D)
  have hf (i : ι) : onSlot i P M = M := by
    ext x y
    have hm : slice i x y M ∈ central D := by
      intro B hb
      have he := slice_products i x y B M
      rw [← he.1,← he.2,h i B hb]
    change P (slice i x y M) (x i) (y i) = _
    rw [hid _ hm]
    change M (update x i (x i)) (update y i (y i)) = _
    simp
  have aux (s : Finset ι) :
      M ∈ Submodule.span ℂ {N | ∃ A : ι → Mat α, (∀ i ∈ s, A i ∈ central D) ∧ box A = N} := by
    induction s using Finset.induction_on with
    | empty => simpa [Set.range] using box_span M
    | @insert i s hi ih =>
      rw [← hf i]
      clear h hf
      induction ih using Submodule.span_induction with
      | mem _ ha =>
        obtain ⟨A,ha,rfl⟩ := ha
        rw [onSlot_box]
        refine Submodule.subset_span ⟨_,?_,rfl⟩
        intro j hj
        by_cases he : j = i
        · subst j; rw [update_self]; exact hp _
        rw [update_of_ne he]
        exact ha j ((mem_insert.mp hj).resolve_left he)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ a ha
  simpa using aux univ

end Upq.Invariant
