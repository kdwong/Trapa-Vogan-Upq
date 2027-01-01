import Upq.CartanGraph

/-! # The symmetric matrix of the Bargmann kernel -/

noncomputable section
open ClassicalFPP Matrix
open scoped ComplexConjugate Matrix
namespace Upq.Cartan
variable {p q : ℕ}
open scoped ComplexOrder
variable (g : RealGroup p q)

abbrev Both (p q : ℕ) := Index p q ⊕ Index p q

/-- Rearrange the two variables as (output positive, input negative)
and (input positive, output negative). -/
def switch : Both p q → Both p q
  | .inl (.inl i) => .inr (.inl i)
  | .inr (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inl (.inr i)
  | .inr (.inr i) => .inr (.inr i)

def exchange : Equiv.Perm (Both p q) :=
  Function.Involutive.toPerm switch (by rintro ((i|i)|(i|i)) <;> rfl)

def joint :=
  fromBlocks 0 (graph g)ᴴᵀ (graph g)ᴴ 0

def kernel := (joint g).submatrix exchange exchange

theorem kernel_symm : (kernel g).IsSymm := by
  rw [Matrix.IsSymm,kernel,transpose_submatrix,joint,fromBlocks_transpose,
    transpose_zero,transpose_transpose]

theorem joint_unitary : joint g ∈ Matrix.unitaryGroup _ ℂ := by
  have h₁ : (graph g)ᴴ * graph g = 1 := mem_unitaryGroup_iff'.mp (graph_unitary g)
  have h₂ : graph g * (graph g)ᴴ = 1 := mem_unitaryGroup_iff.mp (graph_unitary g)
  have h₃ : (graph g)ᴴᵀ * ((graph g)ᴴᵀ)ᴴ = 1 := by
    have he : ((graph g)ᴴᵀ)ᴴ = (graph g)ᵀ := by ext; simp
    rw [he,← transpose_mul,h₂,transpose_one]
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,joint,fromBlocks_conjTranspose,
    fromBlocks_multiply,conjTranspose_zero,conjTranspose_conjTranspose]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,h₁,h₃]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem kernel_unitary : kernel g ∈ Matrix.unitaryGroup _ ℂ := by
  have h : joint g * (joint g)ᴴ = 1 := mem_unitaryGroup_iff.mp (joint_unitary g)
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,kernel,conjTranspose_submatrix,
    submatrix_mul_equiv,h,submatrix_one_equiv]

theorem kernel_one (i j : Both p q) : kernel 1 i j = if j = i.swap then 1 else 0 := by
  rcases i with ((i|i)|(i|i)) <;> rcases j with ((j|j)|(j|j)) <;>
    simp [kernel,joint,graph_one,exchange,Function.Involutive.toPerm,switch,Matrix.one_apply,eq_comm]

end Upq.Cartan
end
