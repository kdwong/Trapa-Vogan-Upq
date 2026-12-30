import Upq.LabelledTriangles
import Upq.PolynomialDifference

/-! # Compact adjoints of the two triangles -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Order
variable (A) (L) (u v : Fin n → ℤ) (z : ℝ)

variable {L} {γ : Weight n} {x : L.Bundle} (hl : L.Rational)
include hl

theorem down_weight (hx : x ∈ L.defining.weight γ) : A.down L u z x ∈ L.defining.weight γ := by
  apply (L.defining_weight _ _).mpr
  intro i
  rw [down_apply]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ((L.defining_weight _ _).mp hx i)) ?_
  apply Submodule.sum_mem
  intro j _
  split
  · exact term_weight hl i j hx
  · exact Submodule.zero_mem _

theorem up_weight (hx : x ∈ L.defining.weight γ) : A.up L u z x ∈ L.defining.weight γ := by
  apply (L.defining_weight _ _).mpr
  intro i
  rw [up_apply]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ((L.defining_weight _ _).mp hx i)) ?_
  apply Submodule.sum_mem
  intro j _
  split
  · exact term_weight hl i j hx
  · exact Submodule.zero_mem _

theorem up_adjoint (x y : L.Bundle) :
    ⟪A.up L u z x,y⟫_ℂ = ⟪x,A.down L u z y⟫_ℂ := by
  simp only [L.bundle_inner,up_apply,down_apply,inner_sub_right,inner_sub_left,
    inner_smul_right,inner_smul_left,map_sub,Complex.conj_ofReal,map_intCast,
    inner_sum,sum_inner,sum_sub_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  split <;> simp [hl.hermitian]

theorem down_adjoint (x y : L.Bundle) :
    ⟪A.down L u z x,y⟫_ℂ = ⟪x,A.up L u z y⟫_ℂ := by
  rw [← inner_conj_symm (A.down L u z x) y,← A.up_adjoint u z hl,inner_conj_symm]

theorem P_adjoint (x y : L.Bundle) :
    ⟪A.P L z x,y⟫_ℂ = ⟪x,A.down L A.lowerEnd z (A.up L A.upperEnd z y)⟫_ℂ := by
  rw [P,Module.End.mul_apply,← down_eq,← up_eq,down_adjoint _ _ _ hl,up_adjoint _ _ _ hl]

end Order
end Upq.Angular
