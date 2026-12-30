import Upq.AttachedInequality

/-! # Adjoint of the sum of contractions -/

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

theorem atPair_link (p : (L.carried (d+1)).V) :
    atPair L i (L.link i p) = (L.power d).tracePair (atPair L i p) := by
  rw [atPair,comp_apply,link_shuffle,swap_apply_right,link_first,comp_apply]

theorem link_inner (p q : (L.carried (d+1)).V) :
    ⟪L.link i p,q⟫_ℂ = ⟪p,L.link i q⟫_ℂ := by
  rw [← atPair_inner i,← atPair_inner i p,atPair_link,atPair_link]
  have e := coupling_inner (L.power d) 0 (atPair L i p) (atPair L i q)
  rw [coupling_apply,coupling_apply,Complex.ofReal_zero,zero_smul,zero_smul,
    zero_sub,zero_sub,inner_neg_left,inner_neg_right,neg_inj] at e
  exact e

theorem deficit_inner (p q : (L.carried (d+1)).V) (r : ℝ) :
    ⟪deficit L (d+1) r p,q⟫_ℂ = ⟪p,deficit L (d+1) r q⟫_ℂ := by
  rw [deficit_apply,deficit_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,sum_inner,inner_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ ↦ link_inner i p q)

theorem deficit_equiv (L : Space n) (d : ℕ) (r : ℝ) (i j : Fin n) (p : (L.carried d).V) :
    (L.carried d).E i j (deficit L d r p) = deficit L d r ((L.carried d).E i j p) := by
  rw [deficit_apply,deficit_apply,map_sub,map_smul,map_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun k _ ↦ L.link_equiv k i j p)

include hl in
theorem deficit_H (A : Order n) (r : ℝ) (p : (L.carried d).V) :
    deficit L d r (A.H (L.carried d) p) = A.H (L.carried d) (deficit L d r p) :=
  (opposition_map (hl.contragredient.power d) (hl.contragredient.power d) _
    (deficit_equiv L d r) _ _).symm

end Order
end Upq.Angular
