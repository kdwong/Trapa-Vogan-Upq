import Upq.PolynomialDescent
import Upq.AuxiliaryAdjoint

/-! # The two Hermitian forms on the compact weight space -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace ComplexConjugate
namespace Upq
open Angular
variable {n : ℕ}

theorem trace_conj {V : Type} [AddCommGroup V] [Module ℂ V] {H : Sesqui V}
    (h : H.IsSymm) (L : Space n) (S R : L.V →ₗ[ℂ] V) :
    conj (tracePair L H S R) = tracePair L H R S :=
  (tracePair_symm L h).eq S R

namespace Angular.Order
variable {A : Order n} {D : Rows} {L : Space n} (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem hermitian {x y : L.V} (hx : x ∈ L.weight A.γ) (hy : y ∈ L.weight A.γ) :
    ⟪A.H L x,y⟫_ℂ = ⟪x,A.H L y⟫_ℂ := by
  obtain ⟨F⟩ := realize ha
  obtain ⟨S,hs⟩ := F.of_vector hl hx
  obtain ⟨R,hr⟩ := F.of_vector hl hy
  rw [← inner_conj_symm x (A.H L y),← hs.trace hr hl,← hr.trace hs hl,trace_conj F.H.hermitian]

theorem polynomial_adjoint {x y : L.Bundle}
    (hx : x ∈ L.defining.weight A.γ) (hy : y ∈ L.defining.weight A.γ) (z : ℝ) :
    ⟪A.H L.defining (A.P L z x),y⟫_ℂ = ⟪A.H L.defining x,A.P L z y⟫_ℂ := by
  obtain ⟨F⟩ := realize ha
  obtain ⟨S,hs⟩ := F.of_vector hl.defining hx
  obtain ⟨R,hr⟩ := F.of_vector hl.defining hy
  rw [← hr.poly_trace hs hl,← (hr.polynomial hl z).trace hs hl.defining]
  exact (auxiliary_adjoint (F.G.units_adjoint F.Y.Y F.H) L z R S).symm

theorem polynomial_hermitian {x y : L.Bundle}
    (hx : x ∈ L.defining.weight A.γ) (hy : y ∈ L.defining.weight A.γ) (z : ℝ) :
    ⟪A.H L.defining (A.P L z x),y⟫_ℂ = ⟪x,A.H L.defining (A.P L z y)⟫_ℂ := by
  rw [polynomial_adjoint ha hl hx hy,hermitian ha hl.defining hx (A.P_weight hl z hy)]

theorem polynomial_radical {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (hr : A.H L.defining x = 0) (z : ℝ) : A.H L.defining (A.P L z x) = 0 := by
  obtain ⟨F⟩ := realize ha
  obtain ⟨S,hs⟩ := F.of_vector hl.defining hx
  rw [(hs.polynomial hl z).vanish hl.defining,(hs.vanish hl.defining).mp hr]
  apply L.column_ext
  intro i v
  simp [Space.auxiliary_apply]

end Angular.Order
end Upq
