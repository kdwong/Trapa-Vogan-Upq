import Upq.EndpointRadical
import Upq.TailPreimage
import Upq.CoverShift

/-! # The image of the return to radial order -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order
variable {k : Fin (n+1)}
    (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ) (hp : (A.prepend x k).Presents (x ::ₘ D))
    (hD : Opposition.positive D) (hP : Opposition.polynomial D (x.v+1))
include ha hh hp hD hP

theorem endpoint_image {δ : Weight n} (hl : L.Simple δ) (hm : M.Simple (frontWeight δ b))
    (F : L.HeadFace M b) (hf : b = x.γ + d) {s : ℝ} (hs : 0 < s)
    {z : M.Bundle} (hz : z ∈ M.defining.weight (frontWeight A.γ x.γ)) :
    ∃ y ∈ M.defining.weight (frontWeight A.γ x.γ),
      A.returning M.defining x.u x.v (A.labelsFrom k)
        ((A.prepend x 0).P M x.v ((A.prepend x 0).P M x.v y + (s:ℂ) • y - z)) = 0 := by
  have he : x.γ = b - d := by omega
  rw [he] at hz
  obtain ⟨u,hu,hu'⟩ := F.tail_preimage hl hm hz
  obtain ⟨w,hw,hz'⟩ := extra_cover ha hl.rational hD hP hs hu
  let f := F.toHeadMap.tailLift hm.rational d
  refine ⟨f w,by rw [he]; exact F.toHeadMap.tail_weight hm.rational hw,?_⟩
  have hr := tail_radical ha hh hp hl.rational hm.rational F hf hD hP hz'
  refine Eq.trans (congrArg _ (same_old A x ?_)) hr
  have hi (v : M.V) : M.remainder 0 (M.insertAt 0 v) = 0 := by
    apply (M.omitAt 0).bundle_ext
    intro i
    rw [M.remainder_apply,Fin.zero_succAbove,M.insert_apply,if_neg (Fin.succ_ne_zero _).symm,
      map_zero]
  unfold f
  rw [endpoint_blocks F.toHeadMap hm.rational hf,map_sub,map_add,map_add,map_smul,hi,
    smul_zero,zero_add,map_smul,map_sub,map_add,map_smul,map_sub,map_add,map_smul,hu']

end Order
end Upq.Angular
