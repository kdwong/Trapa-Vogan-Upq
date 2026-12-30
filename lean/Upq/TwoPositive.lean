import Upq.TwoFactors

/-! # Pullback of the two-factor inequality -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}
variable {H : Module.End ℂ V} {N K : Module.End ℂ W} {D : ℝ → Module.End ℂ W}

namespace TwoFactors
variable (h : TwoFactors H M J B)
include h

theorem pullback (hs : Function.Surjective F) (hf : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪H x,y⟫_ℂ) :
    (H * M * B 1 * (1 + J)).IsPositive := by
  obtain ⟨N,hn,en⟩ := descend h.metric.1 h.positive.1 F hs hf
  obtain ⟨K,hk,ek⟩ := descend h.metric.1 h.swap F hs hf
  choose D hd ed using fun t ↦ descend h.metric.1 (h.adj t) F hs hf
  have hp := h.reduced hs hf hn hk hd en ek ed
  have he (v) : (N * D 1 * (1 + K)) (F v) = F (M (B 1 (v + J v))) := by
    change N (D 1 (F v + K (F v))) = _
    rw [ek,← map_add,ed,en]
  convert! hp.adjoint_conj F using 1
  ext v
  rw [comp_apply,comp_apply,he,adjoint_factor hf]
  rfl

theorem nonnegative : (H * M * B 1 * (1 + J)).IsPositive := by
  obtain ⟨n,F,hf⟩ := gram h.metric
  exact h.pullback (W := ↥F.range) (F := F.rangeRestrict)
    F.surjective_rangeRestrict (fun x y ↦ hf x y)

end TwoFactors
end Upq.Hermitian
