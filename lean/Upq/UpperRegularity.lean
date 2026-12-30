import Upq.BoundaryPoint
import Upq.OffEndpoints

/-! # The open half-line above a first nonnegative auxiliary form -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}
namespace Opposition

theorem lattice_regular (ha : A.Presents D) (hl : L.Rational)
    {a : ℤ} {z : ℝ} (hz : a < z) (hu : z < a+1) : A.Regular L z := by
  have he (k : ℤ) : z ≠ (k : ℝ) := by
    intro hk
    subst z
    have h : a < k := by exact_mod_cast hz
    have h' : k < a + 1 := by exact_mod_cast hu
    omega
  exact Order.regular_off ha hl (fun _ ↦ he _) (fun _ ↦ he _)

theorem upper_regular {a : ℤ} (ht : tests D) (hb : AtMost (2*a) D)
    (he : auxiliary D a) : regularAbove D a := by
  intro n A ha L hl z hz
  rcases lt_trichotomy z (a+1) with hu|hu|hu
  · exact lattice_regular ha hl hz hu
  · rw [hu]
    exact boundary_regular ht ha hb he L hl
  · exact regular_from_auxiliary ht ha hb (he A ha) hz
      (by push_cast; linarith) L hl

end Opposition
end Upq.Angular
