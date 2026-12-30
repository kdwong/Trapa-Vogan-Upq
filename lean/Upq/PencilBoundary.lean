import Upq.PencilKernel

/-! # The endpoint of the interchange identity in Sections 7 and 12 -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}

namespace Interchange
variable (h : Interchange M J B) (hs : Function.Surjective F)
    (hf : ∀ v, adjoint F (F v) = M v)
include h hs hf

theorem crossing : Crossing (fun t ↦ conjugateBy F (pencil J t))
    (fun t ↦ conjugateBy F (B t)) (F ∘ₗ adjoint F) := by
  refine ⟨fun t ↦ ?_,fun t ↦ (h.adj t).conj_adjoint F,?_,?_,strict hs,?_,
    fun t ht ↦ h.kernel hs hf ht,fun x _ ↦ h.start hs hf x⟩
  · exact ((IsSymmetric.one.smul (Complex.conj_ofReal t)).sub h.symm).conj_adjoint F
  · intro t
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,conjugate_apply,hf,h.exchange]
  · intro s t x
    simp only [conjugate_apply,pencil_apply,map_sub,map_smul,comp_apply,Complex.ofReal_sub,
      sub_smul]
    abel
  · exact F.continuous_of_finiteDimensional.comp (h.continuous.comp
      (continuous_fst.prodMk ((adjoint F).continuous_of_finiteDimensional.comp continuous_snd)))

omit hs hf in
theorem boundary {x : V} (hm : x ∈ M.range) (hj : J x = x) :
    0 ≤ square (B 1) x := by
  obtain ⟨n,F,he⟩ := gram h.positive
  let G := F.rangeRestrict
  have hs : Function.Surjective G := range_eq_top.mp F.range_rangeRestrict
  have hf := adjoint_factor (W := ↥F.range) (F := G) (M := M) (fun u v ↦ he u v)
  obtain ⟨y,rfl⟩ := hm
  have ht : conjugateBy G (pencil J 1) (G y) = 0 := by
    rw [conjugate_apply,hf,pencil_apply,Complex.ofReal_one,one_smul,hj,sub_self,map_zero]
  have hh := (h.crossing (W := ↥F.range) hs hf).on_kernel ⟨zero_lt_one,le_rfl⟩ ht
  rwa [conjugate_square,hf] at hh

end Interchange
end Upq.Hermitian
