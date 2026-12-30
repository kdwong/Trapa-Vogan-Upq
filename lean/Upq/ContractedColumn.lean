import Upq.RotateSymmetric
import Upq.PairStability

/-! # The contracted column of the last-row form -/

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

def contracted (A : Order n) (L : Space n) (d : ℕ) (b : ℤ) :=
  L.removePair d ∘ₗ A.P (L.carried d) (b+d)

include hl hq

theorem contracted_mem (b : ℤ) :
    A.contracted L d b q ∈ L.symWeight d A.γ := by
  rw [contracted,comp_apply,removePair,LinearMap.smul_apply]
  apply Submodule.smul_mem
  refine ⟨map_weight _ (L.pairCap_equiv _)
    (A.P_weight (hl.contragredient.power _) _ hq.1),?_⟩
  intro i j hij
  have he : swap i.succ j.succ 0 = 0 :=
    swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  rw [Complex.ofReal_one,one_smul,← pairCap_swap,L.contragredient.shuffle_P he,hq.2.invariant]

include ha hp hb

theorem contract_fused :
    L.removePair d (A.fused L.contragredient b 1 (d+1) q) =
    A.fused L b 1 d (A.contracted L d b q) := by
  rw [contracted,comp_apply,removePair,LinearMap.smul_apply,LinearMap.smul_apply,
    cap_fused ha hl hp hb hq,map_smul]

theorem contract_form :
    L.removePair d (A.H (L.carried (d+1)) (A.fused L.contragredient b 1 (d+1) q)) =
    A.H (L.power d) (A.fused L b 1 d (A.contracted L d b q)) := by
  rw [← contract_fused ha hl hp hb hq,removePair,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,opposition_map (hl.contragredient.power _) (hl.power d) _ (L.pairCap_equiv _)]

end Order
end Upq.Angular
