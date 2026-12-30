import Upq.LinkSymmetry

/-! # The symmetric-power estimate used in the last-row argument -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
open Hermitian.Fusion
variable (hl : L.Rational) (i : Fin (d+1))
variable (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b) (hq : Opposition.polynomial (dual D) a)
    (hm : A.mixedSign (L.power d) b a) (hr : 0 < (n:ℤ)+a+b-1)
    {w : (L.carried (d+1)).V} (hw : w ∈ L.contragredient.symWeight (d+1) A.γ)

include hl ha hp hb hq hm hr hw

theorem mixed_estimate :
    0 ≤ (⟪A.H (L.carried (d+1)) (A.fused L.contragredient b 1 (d+1)
      (deficit L (d+1) (↑((n:ℤ)+a+b-1)+d) (A.carriedQ L (d+1) a w))),w⟫_ℂ).re := by
  let r : ℝ := ↑((n:ℤ)+a+b-1)+d
  have h := mixed_power hl ha hp hb hq hm hr hw.1 hw.2
  have h₁ := positive_fused_mem hl.contragredient ha hp hb hw
  have h₂ := deficit_mem (carried_mem hl hw a) r
  rw [carried_adjoint hl ha (deficit_mem h₁ r).1 hw.1,deficit_inner,deficit_H hl,
    ← hermitian ha (hl.contragredient.power _) h₁.1 h₂.1,
    fused_hermitian ha hl.contragredient hp hb (Or.inl rfl) hw.1 h₂.1 hw.2 h₂.2,
    ← inner_conj_symm,Complex.conj_re] at h
  exact h

end Order
end Upq.Angular
