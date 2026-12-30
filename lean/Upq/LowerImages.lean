import Upq.LowerSymmetric
import Upq.WeightPreimage

/-! # Every vector of a fixed first coordinate is a sum of images of elementary tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace HeadFace
variable (F : HeadFace L M b)

theorem word_image (h : M.Rational) {v} (hv : F.Word d v) :
    ∃ (a : Indices d n) (z : L.V), F.toHeadMap.layer.φ h d (L.elementary a z) = v := by
  induction hv with
  | top v => exact ⟨Fin.elim0,v,rfl⟩
  | step hv i ih =>
    obtain ⟨a,z,rfl⟩ := ih
    refine ⟨Fin.cons i a,z,?_⟩
    rw [LayerMap.φ_elementary,lower_cons,Module.End.mul_apply,LayerMap.φ_elementary]

theorem layer_image (h : M.Rational) :
    F.layer d ≤ LinearMap.range (F.toHeadMap.layer.φ h d) := by
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨a,z,hz⟩ := F.word_image h (show F.Word d v from hv)
  exact ⟨_,hz⟩

theorem φ_preimage {δ : Weight n} (hl : L.Simple δ) (hm : M.Simple (frontWeight δ b))
    {v : M.V} (hv : v ∈ M.weight (frontWeight η (b-d))) :
    ∃ y ∈ (L.power d).weight η, F.toHeadMap.layer.φ hm.rational d y = v := by
  have h₀ : M.E 0 0 v = ((b:ℂ)-d) • v := by simpa using hv 0
  exact (hl.rational.power d).weight_preimage (N := M.tailSpace)
    (F.toHeadMap.layer.φ hm.rational d) (fun i ↦ F.toHeadMap.layer.φ_old hm.rational d i i)
    (fun i ↦ by simpa using hv i.succ) (F.layer_image hm.rational (F.in_layer hl hm h₀))

end HeadFace
end Upq.Angular.Space
