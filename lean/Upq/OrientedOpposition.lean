import Upq.FrontBlocks
import Upq.WeightForm
import Upq.HeadFace

/-! # Changing the signs of the old parameters on the enlarged space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

theorem opposite_action (ha : A.Presents D) (hl : L.Rational) (z : ℝ)
    {y : L.Bundle} (hy : y ∈ L.defining.weight A.γ) :
    A.H L.defining (A.P L z y) =
      A.oriented L A.lowerEnd A.upperEnd z (A.H L.defining y) := by
  let f := A.H L.defining (A.P L z y)
  let g := A.oriented L A.lowerEnd A.upperEnd z (A.H L.defining y)
  have hv : f-g ∈ L.defining.weight A.γ :=
    Submodule.sub_mem _ (A.H_weight hl.defining (A.P_weight hl z hy))
      (A.oriented_weight _ _ _ hl (A.H_weight hl.defining hy))
  have e := polynomial_adjoint ha hl hy hv z
  rw [← inner_conj_symm (A.H L.defining y) _,A.P_adjoint z hl,inner_conj_symm] at e
  change ⟪f,f-g⟫_ℂ = ⟪g,f-g⟫_ℂ at e
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_sub_left,e,sub_self] :
    ⟪f-g,f-g⟫_ℂ = 0))

theorem old_opposite (ha : A.Presents D) (hm : M.Rational) (z : ℝ)
    {y : M.Bundle} (hy : y ∈ M.defining.weight (frontWeight A.γ x.γ)) :
    A.H M.defining.tailSpace ((A.prepend x 0).P M z y) =
      A.marked M x A.lowerEnd A.upperEnd x.u x.v 0 z (A.H M.defining.tailSpace y) := by
  have hq : M.remainder 0 y ∈ (M.omitAt 0).defining.weight A.γ := by
    apply ((M.omitAt 0).defining_weight _ _).mpr
    intro i j
    rw [M.remainder_apply]
    simpa only [Fin.zero_succAbove,Pi.sub_apply,front_old,box,Fin.succ_inj] using
      (M.defining_weight _ _).mp hy i.succ j.succ
  obtain ⟨h₁,h₂⟩ := front_blocks (A := A) (M := M) (x := x) (u := A.upperEnd) (v := A.lowerEnd)
    (a := x.u) (c := x.v) (z := z) (y := y)
  obtain ⟨h₃,h₄⟩ := front_blocks (A := A) (M := M) (x := x) (u := A.lowerEnd) (v := A.upperEnd)
    (a := x.u) (c := x.v) (z := z) (y := A.H (M.defining.omitAt 0) y)
  rw [← marked_P]
  change A.H (M.defining.omitAt 0) _ =
    A.marked M x A.lowerEnd A.upperEnd x.u x.v 0 z (A.H (M.defining.omitAt 0) y)
  apply M.separate (j := 0)
  · rw [← old_component A 0 hm,h₁,h₃,map_smul,map_sub,map_smul,
      old_contraction A 0 hm,old_component A 0 hm,old_remainder A 0 hm]
  · rw [← old_remainder A 0 hm,h₂,h₄,map_sub,old_expansion A 0 hm,
      oriented_P,opposite_action ha (hm.omitAt 0) z hq,map_sub,map_smul,
      old_contraction A 0 hm,old_component A 0 hm,old_remainder A 0 hm]

end Order
end Upq.Angular
