import Upq.FirstEndpoint

/-! # Proposition 9.2 on the first auxiliary multiplicity spaces -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order
open Hermitian
variable {δ : Weight n} (ha : A.Presents D) (hb : AtMost x.γ D)
    (hs : (A.prepend x k).Presents (x ::ₘ D)) (F : L.HeadFace M x.γ)
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ x.γ))

include ha hb hs F hl hm

/-- The comparison on the whole tensor product with the defining
representation. No strict separation is needed at a tie. -/
theorem first_adjoining (he : Extreme x D) (hp : Opposition.positive D) :
    (A.prepend x k).Nonnegative M.defining ↔ A.PolyNonnegative L (x.v+1) := by
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  have hp' : A.PolyNonnegative L (x.u+1) := by
    have hh := Opposition.beyond_upper (a := x.u+1) hp
      (fun y hy ↦ (he.1 y hy).trans (Int.le_add_one le_rfl)) A ha L hl.rational
    simpa only [Int.cast_add,Int.cast_one] using hh
  have hm' : 0 ≤ (x.u:ℝ)-x.v := sub_nonneg.mpr (by exact_mod_cast x.valid)
  refine (first_moments ha hb hs F hl hm).criterion
    (fun _ hu _ hv ↦ hermitian ha hl.rational.defining hu hv)
    (fun _ hu _ hv ↦ hermitian hs hm.rational.defining hu hv)
    (fun _ hu _ hv ↦ polynomial_adjoint ha hl.rational hu hv _)
    (fun _ ↦ A.P_weight hl.rational _) ?_
    (fun _ hv ↦ lift_square F hl.rational hm.rational hs hb' hv)
    (fun _ hu _ hv ↦ HK_symmetric ha hl.rational hu hv _)
    (fun _ hu _ hv ↦ polynomial_hermitian ha hl.rational hu hv _)
    (fun _ hv ↦ endpoint_difference x hv) hm' (hp _ ha _ hl.rational.defining)
    (fun _ hv ↦ lower_positive F hl.rational hm.rational ha hp hv) hp'
    (beyond_onto ha hl.rational he)
  intro q _
  rw [increment,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Row.γ]
  push_cast
  module

end Order
end Upq.Angular
