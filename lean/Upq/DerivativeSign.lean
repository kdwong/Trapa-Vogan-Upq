import Upq.DerivativeRange

/-! # Strict positivity on the kernel modulo the radical -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}
variable {F : Module.End ℂ V} {above : Prop} {x : V}

theorem subspace_null {U : Submodule ℂ V} (hc : C.IsSymmetric)
    (hp : ∀ v ∈ U, 0 ≤ (⟪C v,v⟫_ℂ).re)
    {v : V} (hv : v ∈ U) (h₀ : (⟪C v,v⟫_ℂ).re = 0) :
    ∀ w ∈ U, ⟪w,C v⟫_ℂ = 0 := by
  let T := U.orthogonalProjectionOnto.toLinearMap.comp (C.comp U.subtype)
  have he (u w : U) : ⟪T u,w⟫_ℂ = ⟪C u.val,w.val⟫_ℂ := by
    have h := (Submodule.mem_orthogonal' U _).mp
      (Submodule.sub_starProjection_mem_orthogonal (C u.val)) w.val w.property
    rw [inner_sub_left,sub_eq_zero] at h
    exact h.symm
  have he' (u w : U) : ⟪u,T w⟫_ℂ = ⟪u.val,C w.val⟫_ℂ := by
    rw [← inner_conj_symm u,he,inner_conj_symm]
  have ht : T.IsPositive := by
    constructor
    · intro u w
      rw [he,he',hc]
    · intro w
      rw [he]
      exact hp _ w.property
  have hn : T ⟨v,hv⟩ = 0 := null ht (by rw [he]; exact h₀)
  intro w hw
  exact (he' ⟨w,hw⟩ ⟨v,hv⟩).symm.trans (by rw [hn,inner_zero_right])

theorem RealizedDerivative.positive (h : RealizedDerivative B C F above)
    (hd : Detects B H F) (hc : C.IsSymmetric) (hk : ker H ≤ ker C)
    {v : V} (hv : B v = 0) (hn : H v ≠ 0) :
    0 < (⟪C v,v⟫_ℂ).re ∧ ¬ above := by
  obtain ⟨hp,ha⟩ := h.nonnegative hd hc hk hv
  have ht : 0 < (⟪C v,v⟫_ℂ).re := by
    apply lt_of_le_of_ne hp
    intro he
    exact hn (h.detects hd hc hv (subspace_null (U := ker B) hc
      (fun _ hu ↦ (h.nonnegative hd hc hk hu).1) hv he.symm))
  exact ⟨ht,fun e ↦ ht.ne' (by rw [ha e,Complex.zero_re])⟩

end Upq.Hermitian
