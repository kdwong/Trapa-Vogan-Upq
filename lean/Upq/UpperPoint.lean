import Upq.UpperRegularity
import Upq.MonicPositive
import Upq.LeadingDeletion

/-! # Corollary 7.3. Nonnegativity at an upper endpoint -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

namespace Order

theorem restrictedP_expand (hl : L.Rational) (A : Order n) (a r : ℝ)
    (x : L.defining.weight A.γ) :
    A.restrictedP hl (a+r) x = (r : ℂ)^2 • A.restricted hl.defining x +
      (r : ℂ) • (A.restrictedP hl (a+1) x - A.restrictedP hl (a+0) x -
        A.restricted hl.defining x) + A.restrictedP hl (a+0) x := by
  apply Subtype.ext
  change A.H L.defining (A.P L (a+r) x.val) =
    (r : ℂ)^2 • A.H L.defining x.val +
      (r : ℂ) • (A.H L.defining (A.P L (a+1) x.val) -
        A.H L.defining (A.P L (a+0) x.val) - A.H L.defining x.val) +
          A.H L.defining (A.P L (a+0) x.val)
  simp only [expand_P,map_add,map_sub,map_smul]
  push_cast
  module

theorem positive_from_regular {a : ℝ} (ha : A.Presents D) (hl : L.Rational)
    (hp : A.Nonnegative L.defining) (reg : ∀ z, a < z → A.Regular L z) :
    A.PolyNonnegative L a := by
  have h := Hermitian.monic_positive (fun r ↦ A.restrictedP hl (a+r))
    (hp.psd ha hl.defining) (fun _ ↦ restrictedP_symm ha hl _)
    (restrictedP_expand hl A a)
    (fun r x hx ↦ Subtype.ext (polynomial_radical ha hl x.property (congrArg Subtype.val hx) _))
    (fun r hr x hx ↦ Subtype.ext (reg _ (lt_add_of_pos_right _ hr) _
      x.property (congrArg Subtype.val hx)))
  rw [add_zero] at h
  exact fun x hx ↦ h.2 ⟨x,hx⟩

end Order

theorem Opposition.upper_point {mixed} : (signs mixed).UpperPoint := by
  intro D a hp hb he n A ha L hl
  exact Order.positive_from_regular ha hl (hp A ha _ hl.defining)
    (upper_regular (positive_tests hp) hb he A ha L hl)

end Upq.Angular
