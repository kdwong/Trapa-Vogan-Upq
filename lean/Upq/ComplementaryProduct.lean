import Upq.HodgeBend
import Upq.HodgeMetric

/-! # The product on the complementary exterior power times the dual quadratic -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {L : Space (n+1)} {u v : Weight (n+1)} {A : Order (n+1)}
namespace Order
variable {D : Rows} {i j : Fin (n+1)} {x : L.Bundle}

theorem complementary_Q (ha : A.Presents D) (hl : L.Rational)
    (hx : x ∈ L.contragredient.weight A.γ) (t : ℝ) :
    A.fused L.detInv t (-1) n (L.detInv.hodge (A.Q L (-t) x)) =
      (A.delta t:ℂ) • L.detInv.hodge x := by
  have hm : L.detInv.contragredient.Rational := (hl.twist (-1)).contragredient
  have hw := map_weight _ L.volume_equiv hx
  have h := rotated_volume ha hm t hw (L.detInv.contragredient.volume_signed x)
  apply_fun L.detInv.contragredient.peel L.detInv L.detInv.cap n at h
  rw [A.peel_others _ _ _ L.detInv.cap_eqv,map_smul,L.hodge_bend] at h
  rw [A.Q_as_bend hl hx,show (1:ℝ) - ↑(n+1) - -t = t-n by push_cast; ring]
  exact h

end Order
end Upq.Angular
