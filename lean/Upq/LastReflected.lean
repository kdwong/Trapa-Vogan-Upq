import Upq.LastSimple
import Upq.AuxiliaryTypes
import Upq.ReverseReturn

/-! # Return to the defining polynomial of the original list -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem DualCover.reflected_poly (ha : A.Presents D)
    (hp : Opposition.positive D) (hl : L.Rational) (h : A.DualCover L z) :
    A.reflected.PolyNonnegative L.reflected z := by
  intro w hw
  have he := L.back_weight A hw
  have hc := h.sign ha hl hp he
  have eq := L.reverseAux_inner (A.H L.contragredient (A.Q L z (L.backAux w))) (L.backAux w)
  rw [← L.reverseAux_H hl A (A.Q_weight hl he _),← reflected_P,reverse_back] at eq
  rwa [eq]

variable (ha : A.Presents D) (hb : ∀ i, A.γ i ≤ x.γ)
    (he : (A.prepend x 0).Presents (x ::ₘ D)) (hp : Opposition.positive D)
    (ht : Opposition.polynomial D (x.v+1)) (hq : Opposition.polynomial (dual D) a)
    (hmix : ∀ N : Space n, N.Rational → A.mixedSign N (x.v+1:ℤ) a)
    (hh : 0 < (n:ℤ)+a+x.v) (hv : 0 < a+x.u)
include ha hb he hp ht hq hmix hh hv

theorem last_reflected (hp' : Opposition.positive (x ::ₘ D)) (hm : M.Rational) :
    (A.prepend x 0).reflected.PolyNonnegative M a := by
  apply poly_of_simple hm
  intro N η hN
  have hs := last_simple ha hb he hp ht hq hmix hh hv hN.reflect
  have hr := hs.reflected_poly he hp' hN.rational.reflect
  rwa [N.reflected_twice] at hr

end Order
end Upq.Angular
