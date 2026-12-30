import Upq.Lemma74
import Upq.ProductSymmetry

/-! # The products in (37) preserve the indicated subspaces -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}

namespace Order
variable (ha : A.Presents D) (hl : L.Rational)

include hl in
theorem fused_weight {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
    (z ε : ℝ) : A.fused L z ε d x ∈ (L.power d).weight A.γ := by
  cases d with
  | zero => exact hx
  | succ d =>
    rw [fused,List.ofFn_eq_map]
    generalize List.finRange (d+1) = l
    induction l with
    | nil => exact hx
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
      exact A.position_weight hl i (z+ε*i.val) ih

include hl ha in
theorem fused_symmetry (hp : Opposition.positive D) (hb : Opposition.polynomial D a)
    (he : ε = 1 ∨ ε = -1) {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
    (hs : L.Signed (d := d) ε x) : L.Signed (d := d) ε (A.fused L a ε d x) := by
  cases d with
  | zero => exact hs
  | succ d =>
    let u : (L.power (d+1)).weight A.γ := ⟨x,hx⟩
    intro i j hij
    have h := congrArg Subtype.val ((fusion hl ha hp hb he d).preserves (x := u)
      (fun k l hkl ↦ Subtype.ext (hs k l hkl)) i j hij)
    rw [Space.signed_val,products_val] at h
    exact h

end Order
end Upq.Angular
