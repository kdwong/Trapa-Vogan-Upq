import Upq.TriangularScalars

/-! # Solving the triangular system on the highest line -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {γ : Weight n} {A : Order n} {w : L.Bundle}

namespace Space

def lowerTriangle (L : Space n) (a : Fin n → ℤ) (z : ℝ) : Module.End ℂ L.Bundle :=
  L.assemble fun i ↦ ((z : ℂ) - a i) • L.component i -
    ∑ j ∈ Iio i, L.E j i ∘ₗ L.component j

theorem lower_apply (a : Fin n → ℤ) (z : ℝ) (x : L.Bundle) (i : Fin n) :
    L.component i (L.lowerTriangle a z x) =
    ((z : ℂ) - a i) • L.component i x - ∑ j ∈ Iio i, L.E j i (L.component j x) := by
  simp only [lowerTriangle,assemble_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,comp_apply]

theorem lower_solution (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    {a : Fin n → ℤ} {z : ℝ} (hz : ∀ i, z ≠ (a i : ℝ)) :
    L.lowerTriangle a z (L.triangularVector a z w) = w := by
  apply L.bundle_ext
  intro i
  have hsum : ∑ j ∈ Iio i, L.E j i (L.component j (L.triangularVector a z w)) =
      (∑ j ∈ Iio i, (entry a z j : ℂ)) • -L.component i w := by
    rw [sum_smul]
    apply sum_congr rfl
    intro j hj
    rw [triangular_component,map_smul,highest_component hk (mem_Iio.mp hj) j,if_pos rfl]
  rw [lower_apply,hsum,triangular_component,smul_smul,smul_neg,sub_neg_eq_add,← add_smul,
    triangular_eq i (hz i),one_smul]

end Space

namespace Order

def angular (A : Order n) : Order n := ⟨A.row,Equiv.refl _⟩
def upperEnd (A : Order n) (i : Fin n) : ℤ := (A.row i).u
def lowerEnd (A : Order n) (i : Fin n) : ℤ := (A.row i).v

theorem U_angular (A : Order n) (L : Space n) (z : ℝ) :
    A.angular.U L z = L.lowerTriangle A.upperEnd z := by
  apply LinearMap.ext
  intro x
  apply L.bundle_ext
  intro i
  rw [U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    below_apply,Space.lower_apply,sub_smul,sub_add_eq_sub_sub,← sum_filter]
  rw [show univ.filter (fun j ↦ A.angular.earlier j i) = Iio i by ext; rw [mem_filter,mem_Iio,and_iff_right (mem_univ _)]; rfl]
  rfl

end Order
end Upq.Angular
