import Upq.UpperPoint
import Upq.OffEndpoints

/-! # Signs at and beyond the two extreme endpoints -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order

theorem left_expand (hl : L.Rational) (A : Order n) (a r : ℝ)
    (x : L.defining.weight A.γ) :
    A.restrictedP hl (a-r) x = (r : ℂ)^2 • A.restricted hl.defining x +
      (r : ℂ) • (A.restrictedP hl (a-1) x - A.restrictedP hl (a-0) x -
        A.restricted hl.defining x) + A.restrictedP hl (a-0) x := by
  rw [sub_zero,sub_eq_add_neg a r,sub_eq_add_neg a 1,
    restrictedP_expand hl A a (-r),restrictedP_expand hl A a (-1)]
  push_cast
  rw [add_zero]
  module

theorem positive_from_left {a : ℝ} (ha : A.Presents D) (hl : L.Rational)
    (hp : A.Nonnegative L.defining) (reg : ∀ z, z < a → A.Regular L z) :
    A.PolyNonnegative L a := by
  have h := Hermitian.monic_positive (fun r ↦ A.restrictedP hl (a-r))
    (hp.psd ha hl.defining) (fun _ ↦ restrictedP_symm ha hl _)
    (left_expand hl A a)
    (fun r x hx ↦ Subtype.ext (polynomial_radical ha hl x.property (congrArg Subtype.val hx) _))
    (fun r hr x hx ↦ Subtype.ext (reg _ (sub_lt_self _ hr) _
      x.property (congrArg Subtype.val hx)))
  rw [sub_zero] at h
  exact fun x hx ↦ h.2 ⟨x,hx⟩

end Order
namespace Opposition

theorem beyond_upper (hp : positive D) {a : ℤ} (h : ∀ y ∈ D, y.u ≤ a) :
    polynomial D a := by
  intro n A ha L hl
  apply Order.positive_from_regular ha hl (hp A ha _ hl.defining)
  intro z hz
  by_contra hn
  obtain ⟨y,hy,he⟩ := Order.endpoint_of_singular ha hl hn
  exact hz.not_ge (he.elim (fun e ↦ e.trans_le (by exact_mod_cast h y hy))
    (fun e ↦ e.trans_le (by exact_mod_cast y.valid.trans (h y hy))))

theorem beyond_lower (hp : positive D) {a : ℤ} (h : ∀ y ∈ D, a ≤ y.v) :
    polynomial D a := by
  intro n A ha L hl
  apply Order.positive_from_left ha hl (hp A ha _ hl.defining)
  intro z hz
  by_contra hn
  obtain ⟨y,hy,he⟩ := Order.endpoint_of_singular ha hl hn
  exact hz.not_ge (he.elim (fun e ↦ e.symm ▸ (by exact_mod_cast (h y hy).trans y.valid))
    (fun e ↦ e.symm ▸ (by exact_mod_cast h y hy)))

end Opposition
end Upq.Angular
