import Upq.InverseMoment
import Upq.HeadInverse
import Upq.EndpointMoments
import Upq.ScalarOrder
import Upq.EntryProduct

/-! # Equation (69), including the polarized form -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}

theorem OffLattice.off {z : ℝ} (h : OffLattice z) (A : Order n) : A.Off z :=
  ⟨fun _ ↦ h _,fun _ ↦ h _⟩

namespace Order
variable {x : Row} {k : Fin (n+1)} {R : Rows} (F : L.HeadFace M x.γ)
    (hl : L.Rational) (hm : M.Rational) {p q : L.Bundle}

def firstTerm (x : Row) (z : ℝ) : ℝ := (z-x.u)⁻¹ * (z-x.v)⁻¹

def inverseFactor (x : Row) (z : ℝ) : ℝ := ((z-x.u)⁻¹-1) * ((z-x.v)⁻¹-1)

include hl hm in
theorem compressed_inverse (hs : (A.prepend x k).Presents R) (hb : ∀ i, A.γ i ≤ x.γ)
    (hp : p ∈ L.defining.weight A.γ) (hq : q ∈ L.defining.weight A.γ)
    {z : ℝ} (hz : OffLattice z) {w : M.Bundle} {y : L.Bundle}
    (hw : (A.prepend x k).P M z w = F.lift p) (hy : A.P L z y = L.K x.γ p) :
    ⟪(A.prepend x k).H M.defining (F.lift q),w⟫_ℂ =
      (firstTerm x z : ℂ) * ⟪A.H L.defining (L.K x.γ q),p⟫_ℂ +
      (inverseFactor x z : ℂ) * ⟪A.H L.defining (L.K x.γ q),y⟫_ℂ := by
  obtain ⟨v,hv,he⟩ := first_inverse F hm (hz _) (hz _) hy
  have hh : (A.prepend x k).H M.defining (F.lift q) = F.lift (A.H L.defining q) :=
    A.head_H x k (F.defining hl hm) hl.defining hm.defining hs hb _ hq
  have hmom (m : ℕ) :
      ⟪((A.prepend x k).P M z ^ m) (F.lift p),F.lift (A.H L.defining q)⟫_ℂ =
      ⟪((A.prepend x 0).P M z ^ m) (F.lift p),F.lift (A.H L.defining q)⟫_ℂ := by
    rw [A.prepend_P x 0]
    exact signed_moments (F.defining hl hm) hm hb hp (A.H_weight hl.defining hq)
      (Or.inl ⟨rfl,rfl⟩) k z m
  have e := Hermitian.inverse_moment ((hz.off _).injective M) ((hz.off _).injective M)
    hmom hw hv
  rw [hh,← inner_conj_symm _ w,e,inner_conj_symm,he,Space.K_opposition hl]
  rfl

end Order
end Upq.Angular
