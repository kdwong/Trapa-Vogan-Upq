import Upq.FirstEndpoint
import Upq.KernelDetection

/-! # The polynomial on the weight space beyond the largest endpoint -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} {A : Order n} {L : Space n} {D : Rows} {x : Row}

def weightPolynomial (A : Order n) (hl : L.Rational) (z : ℝ) :
    Module.End ℂ (L.defining.weight A.γ) :=
  (A.P L z).restrict (fun _ ↦ A.P_weight hl z)

def weightCasimir (A : Order n) (hl : L.Rational) (b : ℤ) :
    Module.End ℂ (L.defining.weight A.γ) :=
  (L.K b).restrict (fun _ hp ↦ Space.K_weight hl hp b)

theorem beyond_ne (ha : A.Presents D) (he : Extreme x D) {z : ℝ} (hz : (x.u:ℝ) < z) :
    (∀ i, z ≠ ((A.row i).u : ℝ)) ∧ ∀ i, z ≠ ((A.row i).v : ℝ) := by
  have hu (i) : ((A.row i).u : ℝ) < z :=
    lt_of_le_of_lt (by exact_mod_cast he.1 (A.row i) (ha.1 ▸ A.mem_rows i)) hz
  exact ⟨fun i ↦ (hu i).ne',fun i ↦
    (lt_of_le_of_lt (by exact_mod_cast (A.row i).valid) (hu i)).ne'⟩

theorem upper_pencil (hl : L.Rational) (x : Row) (d : ℝ) :
    A.weightPolynomial hl (x.v+1) + ((x.u-x.v+d : ℝ) : ℂ) •
      (1 + A.weightCasimir hl x.γ + (d : ℂ) • 1) =
    A.weightPolynomial hl (x.u+1+d) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change A.P L (x.v+1) p.val + ((x.u-x.v+d : ℝ) : ℂ) •
    (p.val + L.K x.γ p.val + (d : ℂ) • p.val) = A.P L (x.u+1+d) p.val
  rw [sub_eq_iff_eq_add'.mp (A.difference p.property (x.u+1+d) (x.v+1))]
  rw [Space.K_apply,Space.slope_apply,Row.γ]
  push_cast
  module

theorem upper_onto (ha : A.Presents D) (hl : L.Rational) (he : Extreme x D)
    (d : ℝ) (hd : 0 ≤ d) :
    Function.Surjective ⇑(A.weightPolynomial hl (x.v+1) + ((x.u-x.v+d : ℝ) : ℂ) •
      (1 + A.weightCasimir hl x.γ + (d : ℂ) • 1)) := by
  rw [upper_pencil]
  obtain ⟨hu,hv⟩ := beyond_ne ha he (z := x.u+1+d) (by linarith)
  apply LinearMap.surjective_of_injective
  exact fun _ _ h ↦ Subtype.ext (P_injective L hu hv (congrArg Subtype.val h))

theorem upper_regular (ha : A.Presents D) (hl : L.Rational) (he : Extreme x D)
    (s : ℝ) (hs : 0 < s) :
    ker (A.restrictedP hl (x.u+s)) ≤ ker (A.restricted hl.defining) := by
  obtain ⟨hu,hv⟩ := beyond_ne ha he (lt_add_of_pos_right (x.u : ℝ) hs)
  exact fun y hy ↦ Subtype.ext (regular_off ha hl hu hv _ y.property (congrArg Subtype.val hy))

end Upq.Angular.Order
