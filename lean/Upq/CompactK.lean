import Upq.TriangleAdjoints

/-! # The operator K of Section 11 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

namespace Space

def K (L : Space n) (b : ℤ) : Module.End ℂ L.Bundle :=
  (b : ℂ) • 1 - Order.omegaF L

theorem K_apply (L : Space n) (b : ℤ) (x : L.Bundle) :
    L.K b x = (b:ℂ) • x - Order.omegaF L x := rfl

theorem K_weight (hl : L.Rational) {γ : Weight n} {x : L.Bundle}
    (hx : x ∈ L.defining.weight γ) (b : ℤ) : L.K b x ∈ L.defining.weight γ := by
  apply (L.defining_weight _ _).mpr
  intro i
  rw [K_apply,map_sub,map_smul,Order.casimir_apply]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ((L.defining_weight _ _).mp hx i))
    (Submodule.sum_mem _ (fun j _ ↦ Order.term_weight hl i j hx))

theorem K_symmetric (hl : L.Rational) (b : ℤ) : (L.K b).IsSymmetric := by
  intro x y
  rw [K_apply,K_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    map_intCast]
  congr 1
  simp only [L.bundle_inner,Order.casimir_apply,sum_inner,inner_sum,hl.hermitian]
  rw [sum_comm]

end Space
namespace Order

theorem adjoint_sum {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (b : ℤ) (z : ℝ) :
    A.up L A.upperEnd z x + A.down L A.lowerEnd z x =
      ((2:ℂ)*z-b-1) • x + L.K b x := by
  rw [Space.K_apply]
  apply L.bundle_ext
  intro i
  have he := (L.mem_weight _ _).mp ((L.defining_weight A.γ x).mp hx i) i
  simp only [γ,Row.γ,box,Pi.sub_apply,ite_true,Int.cast_sub,Int.cast_add,Int.cast_one,
    sub_smul,add_smul,one_smul] at he
  rw [map_add,up_apply,down_apply,map_add,map_sub,map_smul,map_smul,← A.two_parts L,he]
  unfold upperEnd lowerEnd
  module

end Order
end Upq.Angular
