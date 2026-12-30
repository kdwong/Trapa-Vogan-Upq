import Upq.CyclicWeight
import Upq.CompactKAction
import Upq.WeightForm

/-! # Regularity on the quotient and the common kernel in Section 12 -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
variable {b : ℤ} {z s : ℝ} (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem HK_symmetric {p q : L.Bundle} (hp : p ∈ L.defining.weight A.γ)
    (hq : q ∈ L.defining.weight A.γ) (b : ℤ) :
    ⟪A.H L.defining (L.K b p),q⟫_ℂ = ⟪p,A.H L.defining (L.K b q)⟫_ℂ := by
  rw [hermitian ha hl.defining (Space.K_weight hl hp _) hq,Space.K_symmetric hl,
    Space.K_opposition hl]

theorem common_kernel (hb : AtMost b D) (z s : ℝ) {p : L.Bundle}
    (hp : p ∈ L.defining.weight A.γ) (hk : A.H L.defining (L.K b p) = 0)
    (he : A.H L.defining (A.P L z p + (s:ℂ) • p) = 0) : A.H L.defining p = 0 := by
  let S := L.defining.weight A.γ ⊓ ker (innerₛₗ ℂ (A.H L.defining p))
  have hS : L.defining.weight A.γ ≤ S := by
    apply cyclic_weight ha hb hl z S inf_le_left
    · intro v hv
      refine ⟨Space.K_weight hl hv _,?_⟩
      change ⟪A.H L.defining p,L.K b v⟫_ℂ = 0
      rw [← Space.K_symmetric hl,← Space.K_opposition hl,hk,inner_zero_left]
    · intro v hv
      refine ⟨A.P_weight hl z hv.1,?_⟩
      change ⟪A.H L.defining p,A.P L z v⟫_ℂ = 0
      have hh : ⟪A.H L.defining p,v⟫_ℂ = 0 := hv.2
      rw [map_add,map_smul] at he
      rw [← polynomial_adjoint ha hl hp hv.1,eq_neg_of_add_eq_zero_left he,
        inner_neg_left,inner_smul_left,hh,mul_zero,neg_zero]
  exact inner_self_eq_zero.mp (hS (A.H_weight hl.defining hp)).2

theorem shifted_regular (hp : A.Nonnegative L.defining) (hq : A.PolyNonnegative L z)
    (hs : 0 < s) {p : L.Bundle} (hw : p ∈ L.defining.weight A.γ)
    (he : A.H L.defining (A.P L z p + (s:ℂ) • p) = 0) : A.H L.defining p = 0 := by
  apply hp.null ha hl.defining hw
  have hh := congrArg (fun v ↦ (⟪v,p⟫_ℂ).re) he
  simp only [map_add,map_smul,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    Complex.add_re,Complex.re_ofReal_mul,inner_zero_left,Complex.zero_re] at hh
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hq p hw]) hs) (hp p hw)

end Order
end Upq.Angular
