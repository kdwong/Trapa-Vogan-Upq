import Upq.CompactJointLine

/-! # Restriction of a joint highest space to the diagonal group -/

noncomputable section
open ClassicalFPP Submodule
open scoped TensorProduct
namespace Upq.Compact
variable {p q : ℕ} {V W Y : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] {E : Action p q V}
  {F : Action p q W} {U R : Action p q Y}

namespace Split
variable (G : UnitaryPair p q)

theorem JointLine.diagonal {μ ν : Dominant p q} {S : Submodule ℂ Y}
    (h : JointLine U R S μ ν) (hu : Rational U) (hr : Rational R) (hc : Mutual U R)
    (hs : Stable U S) (hs' : Stable R S) (e : Y ≃ₗ[ℂ] V)
    (he : ∀ i j, sign i = sign j → ∀ y, E i j (e y) = e (U i j y + R i j y)) :
    ∃ f : ((Fin (G.rep μ).dim → ℂ) ⊗[ℂ] (Fin (G.rep ν).dim → ℂ)) →ₗ[ℂ] V,
      Function.Injective f ∧ LinearMap.range f = S.map e.toLinearMap ∧
        Intertwines (G.diff (G.tensorC μ ν)) E f := by
  obtain ⟨v,hv,hn,hcv⟩ := G.cyclicTop μ
  obtain ⟨w,hw,hm,hcw⟩ := G.cyclicTop ν
  obtain ⟨T,hT,hT',hM,ht⟩ := h.tensor hu hr hc hs hs' (G.rational_diff _) (G.rational_diff _)
    v hv hn hcv w hw hm hcw
  let : Nontrivial (Fin (G.rep μ).dim → ℂ) := nontrivial_of_ne v 0 hn
  have hin : Function.Injective (TensorProduct.lift T) := by
    apply injective_lift (fun _ ↦ G.simple_diff (G.rep μ)) T hT
    intro z hz
    by_contra hne
    have hK : LinearMap.ker (T v) = ⊤ := by
      apply G.simple_diff (G.rep ν)
      · rintro i j hij x hx
        rw [LinearMap.mem_ker,hT' v ⟨(i,j),hij⟩,LinearMap.mem_ker.mp hx,map_zero]
      · exact (Submodule.ne_bot_iff _).mpr ⟨z,LinearMap.mem_ker.mpr (hz v),hne⟩
    exact ht (by rw [LinearMap.ker_eq_top.mp hK]; rfl)
  refine ⟨e.toLinearMap.comp (TensorProduct.lift T),e.injective.comp hin,?_,?_⟩
  · rw [LinearMap.range_comp,hM]
  rintro ⟨⟨i,j⟩,hij⟩ z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change e (TensorProduct.lift T (G.diff (G.tensorC μ ν) i j (x ⊗ₜ[ℂ] y))) = E i j (e (T x y))
    rw [G.tensor_rule μ ν i j,map_add,TensorProduct.lift.tmul,TensorProduct.lift.tmul,he i j hij]
    exact congrArg e (congrArg₂ (· + ·) (hT y ⟨(i,j),hij⟩ x) (hT' x ⟨(i,j),hij⟩ y))

end Split
end Upq.Compact
end
