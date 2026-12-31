import Upq.MatrixCommutant

/-! # Tensor products and permutations in matrix coordinates -/

noncomputable section
namespace Upq.Invariant
open Matrix Finset Function
open scoped Matrix
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Matrix of a tensor product in the tensor product basis. -/
def box (A : ι → Mat α) : Mat (ι → α) :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

omit [Fintype α] [DecidableEq α] [DecidableEq ι] in
theorem box_apply (A : ι → Mat α) (x y : ι → α) : box A x y = ∏ i, A i (x i) (y i) := rfl

omit [Fintype α] [DecidableEq ι] in
@[simp] theorem box_one : box (fun _ : ι ↦ (1 : Mat α)) = 1 := by
  ext x y
  simp only [box_apply, Matrix.one_apply, Fintype.prod_ite_zero,prod_const_one, funext_iff]

omit [DecidableEq α] in
theorem box_mul (A B : ι → Mat α) : box A * box B = box (fun i ↦ A i * B i) := by
  ext x y
  simp only [box_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i (j : α) ↦ A i (x i) j * B i j (y i)).symm

omit [DecidableEq α] [Fintype α] [DecidableEq ι] in
theorem box_adj (A : ι → Mat α) : (box A)ᴴ = box (fun i ↦ (A i)ᴴ) := by
  ext
  simp [box_apply,star_prod]

omit [DecidableEq α] [Fintype α] in
theorem box_update (A : ι → Mat α) (i : ι) (B : Mat α) (x y : ι → α) :
    box (update A i B) x y = B (x i) (y i) * ∏ j ∈ univ.erase i, A j (x j) (y j) := by
  rw [box_apply, ← mul_prod_erase _ _ (mem_univ i), update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1])

def spot (i : ι) (B : Mat α) := box (update (fun _ ↦ 1) i B)

theorem spot_mul (A : ι → Mat α) (i : ι) (B : Mat α) :
    spot i B * box A = box (update A i (B * A i)) := by
  rw [spot,box_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h]

theorem mul_spot (A : ι → Mat α) (i : ι) (B : Mat α) :
    box A * spot i B = box (update A i (A i * B)) := by
  rw [spot,box_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h]

omit [Fintype α] in
theorem spot_adj (i : ι) (B : Mat α) : (spot i B)ᴴ = spot i Bᴴ := by
  rw [spot,box_adj,spot]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h]

/-- Infinitesimal action on the tensor product. -/
def derivation (ι : Type) [Fintype ι] [DecidableEq ι] (B : Mat α) : Mat (ι → α) :=
  ∑ i, spot i B

omit [Fintype α] in
theorem derivation_adj (B : Mat α) : (derivation ι B)ᴴ = derivation ι Bᴴ := by
  simp only [derivation,conjTranspose_sum,spot_adj]

def shuffle (α : Type) [DecidableEq α] (σ : Equiv.Perm ι) : Mat (ι → α) :=
  Matrix.of fun x y ↦ if y = x ∘ σ then 1 else 0

theorem shuffle_mul (σ : Equiv.Perm ι) (A : Mat (ι → α)) (x y : ι → α) :
    (shuffle α σ * A) x y = A (x ∘ σ) y := by
  simp [Matrix.mul_apply,shuffle,ite_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] [Fintype α] in
private theorem comp_symm_iff (σ : Equiv.Perm ι) (x y : ι → α) :
    y = x ∘ σ ↔ x = y ∘ σ.symm := by
  constructor
  · rintro rfl; funext i; simp
  · rintro rfl; funext i; simp

theorem mul_shuffle (σ : Equiv.Perm ι) (A : Mat (ι → α)) (x y : ι → α) :
    (A * shuffle α σ) x y = A x (y ∘ σ.symm) := by
  simp [Matrix.mul_apply,shuffle,mul_ite,comp_symm_iff σ]

omit [Fintype α] [DecidableEq ι] in
theorem shuffle_adj (σ : Equiv.Perm ι) : (shuffle α σ)ᴴ = shuffle α σ.symm := by
  ext x y
  simp only [shuffle,conjTranspose_apply,of_apply,comp_symm_iff σ, apply_ite star,star_one,star_zero]

omit [Fintype α] [DecidableEq ι] in
@[simp] theorem shuffle_refl : shuffle α (Equiv.refl ι) = 1 := by
  ext x y
  simp [shuffle,Matrix.one_apply,eq_comm]

theorem shuffle_comp (σ τ : Equiv.Perm ι) :
    shuffle α σ * shuffle α τ = shuffle α (τ.trans σ) := by
  ext x y
  rw [shuffle_mul]
  rfl

theorem shuffle_box (σ : Equiv.Perm ι) (A : ι → Mat α) :
    shuffle α σ * box A = box (A ∘ σ.symm) * shuffle α σ := by
  ext x y
  rw [shuffle_mul,mul_shuffle,box_apply,box_apply]
  refine Fintype.prod_equiv σ _ _ (fun i ↦ ?_)
  simp

end Upq.Invariant
