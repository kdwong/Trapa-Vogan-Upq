import Upq.FirstMoments
import Upq.EndpointExterior
import Upq.ShiftedRegularity

/-! # The two parameters one unit beyond a pair of endpoints -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order
open Hermitian

theorem beyond_onto (ha : A.Presents D) (hl : L.Rational)
    (he : Extreme x D) (p : L.Bundle) (hp : p ∈ L.defining.weight A.γ) :
    ∃ q ∈ L.defining.weight A.γ, A.P L (x.u+1) q = p := by
  have hu (i) : ((A.row i).u : ℝ) < (x.u:ℝ)+1 := by
    have h := he.1 (A.row i) (ha.1 ▸ A.mem_rows i)
    exact_mod_cast (show (A.row i).u < x.u+1 by omega)
  have hv (i) : ((A.row i).v : ℝ) < (x.u:ℝ)+1 :=
    lt_of_le_of_lt (by exact_mod_cast (A.row i).valid) (hu i)
  have hi := P_injective (A := A) L (fun i ↦ (hu i).ne') (fun i ↦ (hv i).ne')
  obtain ⟨q,hq⟩ := LinearMap.surjective_of_injective hi p
  exact ⟨q,preimage_stable hi _ (fun _ ↦ A.P_weight hl _) (hq.symm ▸ hp),hq⟩

theorem endpoint_difference (x : Row) {p : L.Bundle} (hp : p ∈ L.defining.weight A.γ) :
    A.P L (x.v+1) p = A.P L (x.u+1) p -
      ((x.u-x.v : ℝ) : ℂ) • (p + L.K x.γ p) := by
  have h := A.difference hp (x.v+1) (x.u+1)
  rw [sub_eq_iff_eq_add.mp h,Space.slope_apply,Space.K_apply,Row.γ]
  push_cast
  module

theorem lower_positive {b : ℤ} (F : L.HeadFace M b) (hl : L.Rational) (hm : M.Rational)
    (ha : A.Presents D) (hp : Opposition.positive D)
    {p : L.Bundle} (hw : p ∈ L.defining.weight A.γ) :
    0 ≤ square (A.H L.defining * L.K b) p := by
  have he (i j v) : M.tailSpace.E i j (F.lower v) = F.lower (L.defining.E i j v) :=
    F.old_lower hm _ _ _
  have hv : F.lower p ∈ M.tailSpace.weight A.γ := fun i ↦ by rw [he,hw,map_smul]
  have hh := hp A ha M.tailSpace hm.tailSpace _ hv
  rw [Space.opposition_map hl.defining hm.tailSpace F.lower he,F.lower_apply p,inner_sum] at hh
  rw [square,pairRe,Module.End.mul_apply,Space.K_opposition hl,L.bundle_inner]
  simpa only [← hm.hermitian,F.cross_lower hm,F.isometry] using hh

end Order
end Upq.Angular
