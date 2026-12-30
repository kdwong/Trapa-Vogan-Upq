import Upq.AttachedPair

/-! # The mixed symmetric-power hypotheses obtained from one defining factor -/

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

theorem joined_symm (ha : A.Presents D) (a b : ℤ) (s : ℝ) :
    (A.joined hl a b i s).IsSymmetric := by
  intro p q
  change ⟪(A.joined hl a b i s p).val,q.val⟫_ℂ =
    ⟪p.val,(A.joined hl a b i s q).val⟫_ℂ
  rw [← atPair_inner i,← atPair_inner i p.val,joined_at,joined_at]
  exact mixed_hermitian ha (hl.power _) (atPair_weight i p.property) (atPair_weight i q.property) _ _

theorem joined_positive (ha : A.Presents D)
    (hp : A.mixedSign (L.power d) b a) : (A.joined hl a b i 0).IsPositive := by
  refine ⟨joined_symm hl i ha a b 0,fun p ↦ ?_⟩
  change 0 ≤ (⟪(A.joined hl a b i 0 p).val,p.val⟫_ℂ).re
  rw [← atPair_inner i,joined_at,add_zero]
  exact hp _ (atPair_weight i p.property)

end Order
end Upq.Angular
