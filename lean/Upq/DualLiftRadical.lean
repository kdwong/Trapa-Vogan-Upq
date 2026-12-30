import Upq.LastPreimage
import Upq.SingularRadical

/-! # Application of the radical assertion of Proposition 8.4 to the dual factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (ha : A.Presents D) (hb : ∀ i, A.γ i ≤ x.γ)
    (he : (A.prepend x 0).Presents (x ::ₘ D)) (hl : L.Rational) (hm : M.Rational)
    (F : L.HeadMap M b) (hp : Opposition.positive D) (ht : Opposition.polynomial D (x.v+1))

include ha hb he hl hp ht in
theorem dualLift_radical (hf : b = x.γ + d)
    {q : (L.carried d).V} (hw : q ∈ L.contragredient.symWeight d A.γ)
    (hz : A.H (L.carried d) (A.fused L.contragredient (x.v+1:ℤ) 1 d q) = 0) :
    (A.prepend x 0).H M.contragredient (F.dualLift hm d q) = 0 := by
  refine singular_radical ha hb he hl.contragredient hm.contragredient
    F.dualHead hf hp ht hw hz ?_ ?_
  · rw [prepend_γ,show x.γ = b-d by omega]
    exact F.dualLift_weight hm hw.1
  · rw [approach,labels_zero,List.reverse_nil]
    rfl

theorem last_residual (s : ℝ)
    {r p : (L.power d).V} {q y : (L.carried (d+1)).V}
    (h₀ : A.firstColumn L x a d p y + (s:ℂ) • p = r) :
    F.lastLift hm d (A.firstColumn L x a d p y) (A.secondColumn L x a b d p y) +
      (s:ℂ) • F.lastLift hm d p y - F.lastLift hm d r q =
    F.dualLift hm (d+1) (A.secondColumn L x a b d p y + (s:ℂ) • y - q) := by
  subst r
  simp only [HeadMap.lastLift,map_add,map_sub,map_smul,smul_add]
  abel

end Order
end Upq.Angular
