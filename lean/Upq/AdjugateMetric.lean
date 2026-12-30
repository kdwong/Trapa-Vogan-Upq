import Upq.AdjugateIdentity

/-! # The adjugate is self-adjoint for the opposition form -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable {y : L.Bundle}

theorem adjugate_adjoint (ha : A.Presents D) (hl : L.Rational)
    (hx : x ∈ L.defining.weight A.γ) (hy : y ∈ L.defining.weight A.γ) (t : ℝ) :
    ⟪A.H L.defining (A.adjugate L t x),y⟫_ℂ =
      ⟪A.H L.defining x,A.adjugate L t y⟫_ℂ := by
  refine A.off_ext
    (((A.H L.defining).continuous_of_finiteDimensional.comp
      (A.adjugate_cont L (continuous_const (y := x)))).inner continuous_const)
    (continuous_const.inner (A.adjugate_cont L (continuous_const (y := y)))) ?_ t
  intro z hz
  obtain ⟨v,hv,rfl⟩ := hz.solve hl hx
  obtain ⟨w,hw,rfl⟩ := hz.solve hl hy
  change ⟪A.H L.defining (A.adjugate L z (A.P L z v)),A.P L z w⟫_ℂ =
    ⟪A.H L.defining (A.P L z v),A.adjugate L z (A.P L z w)⟫_ℂ
  rw [adjugate_P,adjugate_P,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,polynomial_adjoint ha hl hv hw]

theorem adjugate_hermitian (ha : A.Presents D) (hl : L.Rational)
    (hx : x ∈ L.defining.weight A.γ) (hy : y ∈ L.defining.weight A.γ) (t : ℝ) :
    ⟪A.H L.defining (A.adjugate L t x),y⟫_ℂ =
      ⟪x,A.H L.defining (A.adjugate L t y)⟫_ℂ := by
  rw [adjugate_adjoint ha hl hx hy,hermitian ha hl.defining hx (adjugate_weight hl hy t)]

end Order
end Upq.Angular
