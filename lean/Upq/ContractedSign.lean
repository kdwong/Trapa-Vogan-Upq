import Upq.ContractedColumn

/-! # The positive term obtained from the lower symmetric power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b)
    {q : (L.carried (d+1)).V} (hq : q ∈ L.contragredient.symWeight (d+1) A.γ)
include ha hl hp hb hq

theorem contracted_estimate :
    0 ≤ (⟪A.H (L.carried (d+1)) (A.fused L.contragredient b 1 (d+1)
      (L.symCup d (A.contracted L d b q))),q⟫_ℂ).re := by
  have hg := contracted_mem hl hq b
  have hy := symCup_mem ha hl hp hb hg
  have hs := sym_H hl.contragredient (positive_fused_mem hl.contragredient ha hp hb hq)
  have he := lemma74 ha hl hp hb (Or.inl rfl) hg.1 hg.2
  rw [fused_hermitian ha hl.contragredient hp hb (Or.inl rfl) hy.1 hq.1 hy.2 hq.2,
    symCup_inner _ _ hs.2]
  rw [← inner_conj_symm,Complex.conj_re,← contract_form ha hl hp hb hq,
    removePair,LinearMap.smul_apply,inner_smul_right,← Complex.ofReal_natCast,
    Complex.re_ofReal_mul] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

end Order
end Upq.Angular
