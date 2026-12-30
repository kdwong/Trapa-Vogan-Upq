import Upq.ComplementaryAdjugate

/-! # The exterior-power inequality implies positivity of the adjugate -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {L : Space (n+1)} {u v : Weight (n+1)} {A : Order (n+1)}
namespace Order
variable {D : Rows} {i j : Fin (n+1)} {x : L.reflected.Bundle} {a : ℤ}

def AdjPositive {m : ℕ} (A : Order m) (t : ℝ) : Prop :=
  ∀ (L : Space m), L.Rational → ∀ x ∈ L.defining.weight A.γ,
    0 ≤ (⟪A.H L.defining (A.adjugate L t x),x⟫_ℂ).re

theorem adjugate_reflected (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D a) : A.reflected.AdjPositive (-(a:ℝ)) := by
  intro M hm
  obtain ⟨L,hl,rfl⟩ := M.reflect_surj hm
  intro x hx
  have ht : L.detInv.Rational := hl.twist (-1)
  have hw := L.back_weight A hx
  have h := lemma74 ha ht hp hb (Or.inr rfl)
    (map_weight _ L.hodge_equiv hw) (L.detInv.hodge_signed _)
  have he := complementary_adjugate ha hl hx (-(a:ℝ))
  rw [neg_neg] at he
  rw [he,opposition_map hl.contragredient (ht.power n) _ L.hodge_equiv,
    hodge_inner,Complex.re_ofReal_mul] at h
  have hy := L.back_weight A (adjugate_weight hl.reflect hx (-(a:ℝ)))
  rw [← L.reverseAux_inner,L.reverseAux_H hl A hy |>.symm,
    L.reverse_back,L.reverse_back] at h
  exact nonneg_of_mul_nonneg_right h (completions_pos n)

theorem adjugate_positive (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial (dual D) (-a)) : A.AdjPositive a := by
  have h := adjugate_reflected ha.reflect ((Opposition.dual_positive D).mpr hp) hb
  simpa only [reflected_twice,Int.cast_neg,neg_neg] using h

end Order
end Upq.Angular
