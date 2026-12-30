import Upq.DetectedVector

/-! # The derivative form on the kernel, tested against prescribed vectors -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}
variable {F : Module.End ℂ V} {above : Prop} {x : V}

def RealizedDerivative (B C F : Module.End ℂ V) (above : Prop) : Prop :=
  ∀ x, ∃ u, B u = 0 ∧ (∀ v, B v = 0 → ⟪v,C u⟫_ℂ = ⟪v,F x⟫_ℂ) ∧
    0 ≤ (⟪C u,u⟫_ℂ).re ∧ (above → ⟪C u,u⟫_ℂ = 0)

theorem realized_derivative (hs : B.IsSymmetric) (hd : Detects B H F)
    (hb : ker H ≤ ker B) (hc : ker H ≤ ker C)
    (hf : ∀ z v, H v = 0 → ⟪F z,v⟫_ℂ = 0)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (he : ∀ x, ∃ y : ℕ → V, Tested F above x r y ∧
      ∀ k, B (y k) + (r k:ℂ) • C (y k) + (r k:ℂ)^2 • H (y k) = F x) :
    RealizedDerivative B C F above := by
  intro x
  obtain ⟨y,h,he⟩ := he x
  choose d hd' v hv heq using fun k ↦ Submodule.mem_sup.mp
    (show y k ∈ ker H ⊔ (ker H)ᗮ by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      exact Submodule.mem_top)
  have h₁ : Tested F above x r v := by
    intro z φ hφ
    have e := h z φ hφ
    simp only [← heq,inner_add_right,hf _ _ (hd' _),zero_add] at e
    exact e
  have h₂ (k) : B (v k) + (r k : ℂ) • C (v k) + (r k : ℂ)^2 • H (v k) = F x := by
    have h' := he k
    rw [← heq k,map_add,map_add,map_add,show B (d k) = 0 from hb (hd' k),
      show C (d k) = 0 from hc (hd' k),show H (d k) = 0 from hd' k,
      zero_add,zero_add,zero_add] at h'
    exact h'
  obtain ⟨φ,u,hm,hu,hB,hC,_⟩ := detected_vector hs hd h₁ hr hn hv h₂
  obtain ⟨ψ,a,hψ,ha,hdg,hh⟩ := h₁ x φ hm
  have hh' := ((tendsto_const_nhds (x := F x)).inner (𝕜 := ℂ) hu).comp hψ.tendsto_atTop
  simp only [Function.comp_apply,inner_smul_right] at ha hh'
  have h₃ : ⟪C u,u⟫_ℂ = a := by
    rw [← inner_conj_symm (C u) u,hC u hB,inner_conj_symm]
    exact tendsto_nhds_unique hh' ha
  refine ⟨u,hB,hC,?_,?_⟩ <;> rw [h₃]
  · exact hdg rfl
  · exact hh

end Upq.Hermitian
