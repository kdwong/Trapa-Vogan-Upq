import Upq.ProjectionPencil

/-! # The projected product on a space with a singular metric -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}
variable {H : Module.End ℂ V} {N K : Module.End ℂ W} {D : ℝ → Module.End ℂ W}


namespace WeightedPencil
variable (h : WeightedPencil H M J B) {Z : Module.End ℂ V}
    (hz : (H*Z).IsSymmetric) (hk : ∀ x, J (Z x) = Z x)
    (hi : ∀ x, J x = x → Z x = x)
include h hz hk hi

theorem pullback (hs : Function.Surjective F) (hf : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪H x,y⟫_ℂ) :
    (H * M * B 1 * Z).IsPositive := by
  obtain ⟨N,hn,en⟩ := descend h.metric.1 h.positive.1 F hs hf
  obtain ⟨K,hk',ek⟩ := descend h.metric.1 h.swap F hs hf
  obtain ⟨U,hu,eu⟩ := descend h.metric.1 hz F hs hf
  choose D hd ed using fun t ↦ descend h.metric.1 (h.adj t) F hs hf
  have hr := h.reduced hs hf hn hk' hd en ek ed
  have hp : (N*D 1*U).IsPositive := by
    apply hr.projected hu
    · intro v
      obtain ⟨x,rfl⟩ := hs v
      rw [eu,ek,hk]
    · intro v
      obtain ⟨x,rfl⟩ := hs v
      rw [eu,ed,en,eu,hi]
      have e := h.exchange 1 (Z x)
      simp only [pencil_apply,Complex.ofReal_one,one_smul,hk,sub_self,map_zero] at e
      exact (sub_eq_zero.mp e).symm
    · intro v
      obtain ⟨x,rfl⟩ := hs v
      rw [eu,eu,hi _ (hk _)]
  have he (v) : (N * D 1 * U) (F v) = F (M (B 1 (Z v))) := by
    rw [Module.End.mul_apply,Module.End.mul_apply,eu,ed,en]
  convert! hp.adjoint_conj F using 1
  ext v
  rw [comp_apply,comp_apply,he,adjoint_factor hf]
  rfl

theorem projected : (H * M * B 1 * Z).IsPositive := by
  obtain ⟨n,F,hf⟩ := gram h.metric
  exact h.pullback hz hk hi (W := ↥F.range) (F := F.rangeRestrict)
    F.surjective_rangeRestrict (fun x y ↦ hf x y)

end WeightedPencil
end Upq.Hermitian
