import Upq.LowerTriangle

/-! # The adjoint triangular system and the diagonal inverse coefficient -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {γ : Weight n} {A : Order n} {w : L.Bundle}
namespace Order

theorem T_angular (A : Order n) (hl : L.Rational) (z : ℝ) (x y : L.Bundle) :
    ⟪x,A.angular.T L z y⟫_ℂ = ⟪L.lowerTriangle A.lowerEnd z x,y⟫_ℂ := by
  simp only [L.bundle_inner,T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_sub,map_smul,above_apply,Space.lower_apply,inner_sub_right,
    inner_sub_left,inner_smul_right,inner_smul_left,map_sub,Complex.conj_ofReal,map_intCast,
    sub_mul,inner_sum,sum_inner,hl.hermitian,sub_add_eq_sub_sub,sum_sub_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← show univ.filter (fun i ↦ A.angular.earlier i j) = Iio j by
    ext; rw [mem_filter,mem_Iio,and_iff_right (mem_univ _)]; rfl, sum_filter]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem angular_scalar {z : ℝ} {y : L.Bundle} (hl : L.Rational)
    (hk : ∀ i j, i < j → L.defining.E i j w = 0)
    (hu : ∀ i, z ≠ (A.upperEnd i : ℝ)) (hv : ∀ i, z ≠ (A.lowerEnd i : ℝ))
    (he : A.angular.P L z y = w) :
    (⟪w,y⟫_ℂ).re = ∑ i, L.mass w i * (entry A.upperEnd z i * entry A.lowerEnd z i) := by
  have hu' : A.angular.T L z y = L.triangularVector A.upperEnd z w := by
    apply U_injective (A := A.angular) L hu
    change A.angular.P L z y = _
    rw [he,A.U_angular,Space.lower_solution hk hu]
  have hv' := A.T_angular hl z (L.triangularVector A.lowerEnd z w) y
  rw [hu',Space.lower_solution hk hv] at hv'
  rw [← hv',L.bundle_inner,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Space.triangular_component,Space.triangular_component,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Space.mass]
  ring

end Order
end Upq.Angular
