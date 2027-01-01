import Upq.CartanInverse
import Upq.Units

/-! # The two graph equations for a pseudo-unitary transformation -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

variable (τ : ℂ →+* ℂ)

def pull (M : Matrix (Index p q) (Index p q) ℂ) (v : Index p q → ℂ) (i : Index p q) :=
  ∑ k, τ (M k i) * v k

theorem pull_mul (M N : Matrix (Index p q) (Index p q) ℂ) (v) :
    pull τ (M*N) v = pull τ N (pull τ M v) := by
  funext i
  simp only [pull,Matrix.mul_apply,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

theorem pull_one (v : Index p q → ℂ) : pull τ 1 v = v := by
  funext i
  simp [pull,Matrix.one_apply,ite_mul]

def difference (v w : Index p q → ℂ) : Index p q → ℂ :=
  Sum.elim (fun i ↦ v (.inl i)) (fun i ↦ -w (.inr i))

variable (g : RealGroup p q)

theorem graph_iff (v w : Index p q → ℂ) :
    v = pull τ (graph g) w ↔ difference v w = pull τ (parts g) (difference w v) := by
  have hi : Function.Injective (pull τ (incoming g)) := by
    intro x y e
    have H := congrArg (pull τ (incoming g)⁻¹) e
    rwa [← pull_mul,← pull_mul,Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (incoming_unit g)),pull_one,pull_one] at H
  rw [← hi.eq_iff,← pull_mul,graph_coeff,funext_iff,funext_iff]
  apply forall_congr'
  rintro (i|i) <;>
    simp [pull,incoming,outgoing,difference,Fintype.sum_sum_type,Matrix.one_apply,
      Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,
      ite_mul] <;> constructor <;> intro h <;> linear_combination h

theorem graph_other_iff (v w : Index p q → ℂ) :
    w = pull τ (graph g)ᴴ v ↔ v = pull τ (graph g) w := by
  constructor
  · intro h
    rw [h,← pull_mul,← star_eq_conjTranspose,mem_unitaryGroup_iff'.mp (graph_unitary g),pull_one]
  · intro h
    rw [h,← pull_mul,← star_eq_conjTranspose,mem_unitaryGroup_iff.mp (graph_unitary g),pull_one]

end Upq.Cartan
end
