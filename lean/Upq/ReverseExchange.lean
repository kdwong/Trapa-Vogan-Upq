import Upq.RisingSymmetry

/-! # The adjoints satisfy the linear interchange relation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}

variable (hl : L.Rational) {i j : Fin (d+1)}
include hl in
theorem line_adjoint (A : Order n) (u : Weight n)
    (i : Fin (d+1)) (z : ℝ) (x y : (L.power (d+1)).V) :
    ⟪A.line L u i z x,y⟫_ℂ = ⟪x,A.reverse.line L u i z y⟫_ℂ := by
  rw [line_apply,line_apply,L.shuffle_adjoint,swap_inv,A.down_adjoint u z (hl.power d),
    L.shuffle_adjoint,swap_inv,reverse_down]

theorem LinearExchange.reverse (he : A.LinearExchange u) : A.reverse.LinearExchange u := by
  intro d L i j x hl hij hx z r
  let S := L.shuffle (swap i j)
  let D := Angular.difference S ((z:ℂ)-r) (A.reverse.line L u i z) (A.reverse.line L u j r) x
  have hs {v : (L.power (d+1)).V} (hv : v ∈ (L.power (d+1)).weight A.γ) :
      S v ∈ (L.power (d+1)).weight A.γ := L.shuffle_weight _ hv
  have hu (k w) {v : (L.power (d+1)).V} (hv : v ∈ (L.power (d+1)).weight A.γ) :
      A.reverse.line L u k w v ∈ (L.power (d+1)).weight A.γ :=
    A.reverse.line_weight L u hl hv k w
  have hd : D ∈ (L.power (d+1)).weight A.γ :=
    Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hu _ _ (hu _ _ hx))) (hs (hu _ _ (hu _ _ hx))))
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (hu _ _ (hu _ _ hx)))
        (hu _ _ (hu _ _ (hs hx))))
  have eq : ⟪D,D⟫_ℂ = -⟪Angular.difference S ((z:ℂ)-r)
      (A.line L u i z) (A.line L u j r) D,x⟫_ℂ := by
    change ⟪D,Angular.difference S _ _ _ x⟫_ℂ = _
    simp only [S,Angular.difference,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,map_sub,Complex.conj_ofReal,line_adjoint hl,
      L.shuffle_adjoint,swap_inv]
    abel
  rw [show Angular.difference S _ _ _ D = 0 from he hl hij hd z r,inner_zero_left,neg_zero] at eq
  exact inner_self_eq_zero.mp eq

theorem reverse_upper (ha : A.Presents D) : A.LinearExchange A.lowerEnd := by
  have h : A.reverse.reverse.LinearExchange A.lowerEnd := LinearExchange.reverse (upper_exchange ha)
  rw [reverse_reverse] at h
  exact @h

end Order
end Upq.Angular
