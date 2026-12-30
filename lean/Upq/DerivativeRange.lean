import Upq.DetectedPairing

/-! # Recovery of the derivative form from its prescribed pairings -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}
variable {F : Module.End ℂ V} {above : Prop} {x : V}

theorem Detects.range (h : Detects B H F) (hc : C.IsSymmetric)
    (hk : ker H ≤ ker C) (v : V) :
    ∃ x, ∀ w, B w = 0 → ⟪w,C v⟫_ℂ = ⟪w,F x⟫_ℂ := by
  have hm : C v ∈ LinearMap.range F ⊔ (ker B)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range F ⊔ (ker B)ᗮ),
      Submodule.mem_orthogonal']
    intro y hy
    have hB : y ∈ ker B := by
      rw [← Submodule.orthogonal_orthogonal (ker B)]
      exact Submodule.orthogonal_le (le_sup_right : (ker B)ᗮ ≤ LinearMap.range F ⊔ (ker B)ᗮ) hy
    have hy' : H y = 0 := h y hB fun z ↦ (Submodule.mem_orthogonal _ _).mp hy _
      (Submodule.mem_sup_left (LinearMap.mem_range_self _ z))
    rw [hc,show C y = 0 from hk hy',inner_zero_right]
  obtain ⟨_,⟨x,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp hm
  refine ⟨x,fun w hw ↦ ?_⟩
  rw [← he,inner_add_right,(Submodule.mem_orthogonal _ _).mp hz w hw,add_zero]

omit [FiniteDimensional ℂ V] in
theorem RealizedDerivative.detects (h : RealizedDerivative B C F above)
    (hd : Detects B H F) (hc : C.IsSymmetric)
    {v : V} (hv : B v = 0) (ho : ∀ u, B u = 0 → ⟪u,C v⟫_ℂ = 0) : H v = 0 := by
  apply hd v hv
  intro z
  obtain ⟨u,hu,he,_⟩ := h z
  rw [← inner_conj_symm (F z) v,← he v hv,← hc,← inner_conj_symm (C v) u,
    ho u hu,map_zero,map_zero]

theorem RealizedDerivative.nonnegative (h : RealizedDerivative B C F above)
    (hd : Detects B H F) (hc : C.IsSymmetric) (hk : ker H ≤ ker C)
    {v : V} (hv : B v = 0) :
    0 ≤ (⟪C v,v⟫_ℂ).re ∧ (above → ⟪C v,v⟫_ℂ = 0) := by
  obtain ⟨z,hz⟩ := hd.range hc hk v
  obtain ⟨u,hu,he,hp,ha⟩ := h z
  have eq (w) (hw : B w = 0) : ⟪w,C v⟫_ℂ = ⟪w,C u⟫_ℂ :=
    (hz w hw).trans (he w hw).symm
  have hh : C v = C u := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hk
    apply h.detects hd hc (by rw [map_sub,hv,hu,sub_zero])
    intro w hw
    rw [map_sub,inner_sub_right,eq w hw,sub_self]
  have h' : ⟪C v,v⟫_ℂ = ⟪C u,u⟫_ℂ := by rw [hh,hc,hh,← hc]
  rw [h']
  exact ⟨hp,ha⟩

end Upq.Hermitian
