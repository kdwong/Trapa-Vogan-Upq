import Upq.DerivativeForm
import Upq.RegularImage

/-! # Exclusion of all singularities above the Casimir bound -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

namespace Opposition

theorem regular_from_auxiliary {a z : ℝ} {b : ℤ} (ht : tests D) (ha : A.Presents D)
    (hb : AtMost b D) (hp : ∀ δ, Subtract A.γ δ → ∀ L : Space n, L.Simple δ →
      A.PolyNonnegative L a) (hz : a < z) (hc : (b : ℝ) + 1 < z+a) :
    A.Everywhere z := by
  apply (Order.everywhere_iff ha).mpr
  intro δ hd L hl x hx _
  have hr : A.Regular L z := by
    intro v hv he
    by_contra hn
    have hi := strict_increase ht ha hb hd hl hv hn hz hc
    have h₀ : A.quadraticForm L z v = 0 := by simp [Order.quadraticForm,he]
    exact (hp δ hd L hl v hv).not_gt (hi.trans_eq h₀)
  exact hr.preimage hl.rational hx

theorem upper_bound {mixed} : (signs mixed).UpperBound := by
  intro D b a t ht hb he hlt hle n A ha L hl z hz
  have hi : (b : ℝ)+1-a ≤ t := by exact_mod_cast hle
  have hj : (2 : ℝ)*a < b := by exact_mod_cast hlt
  exact regular_from_auxiliary ht ha hb (he A ha) (by linarith) (by linarith) L hl

end Opposition
end Upq.Angular
