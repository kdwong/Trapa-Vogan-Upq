import Upq.ResidueLimit

/-! # A finite residue on a subspace detecting the kernel -/

noncomputable section
open LinearMap Set Filter Topology
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {B C H : Module.End ℂ V} {r : ℕ → ℝ} {y : ℕ → V} {w : V}
variable {F : Module.End ℂ V} {above : Prop} {x : V}

def Detects (B H F : Module.End ℂ V) : Prop :=
  ∀ v, B v = 0 → (∀ z, ⟪F z,v⟫_ℂ = 0) → H v = 0

def Tested (F : Module.End ℂ V) (above : Prop) (x : V) (r : ℕ → ℝ) (y : ℕ → V) : Prop :=
  ∀ z, ∀ φ : ℕ → ℕ, StrictMono φ →
    ResidueLimit (x = z) above (r ∘ φ) (fun k ↦ ⟪F z,y (φ k)⟫_ℂ)

omit [FiniteDimensional ℂ V] in
theorem Tested.vanish (h : Tested F above x r y) {φ : ℕ → ℕ} (hm : StrictMono φ)
    {b : ℕ → ℂ} (hb : Tendsto b atTop (𝓝 0)) {v : V}
    (hv : Tendsto (fun k ↦ b k • (r (φ k):ℂ) • y (φ k)) atTop (𝓝 v)) :
    ∀ z, ⟪F z,v⟫_ℂ = 0 := by
  intro z
  obtain ⟨ψ,a,hψ,ha,_⟩ := h z φ hm
  have h₁ := ((tendsto_const_nhds (x := F z)).inner (𝕜 := ℂ) hv).comp hψ.tendsto_atTop
  have h₂ := (hb.comp hψ.tendsto_atTop).mul ha
  rw [zero_mul] at h₂
  simp only [Function.comp_apply,inner_smul_right] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

theorem detected_vector (hs : B.IsSymmetric) (hd : Detects B H F)
    (h : Tested F above x r y) (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, r k ≠ 0)
    (hy : ∀ k, y k ∈ (ker H)ᗮ)
    (he : ∀ k, B (y k) + (r k:ℂ) • C (y k) + (r k:ℂ)^2 • H (y k) = F x) :
    ∃ (φ : ℕ → ℕ) (u : V), StrictMono φ ∧
      Tendsto (fun k ↦ (r (φ k):ℂ) • y (φ k)) atTop (𝓝 u) ∧
      B u = 0 ∧ (∀ v, B v = 0 → ⟪v,C u⟫_ℂ = ⟪v,F x⟫_ℂ) ∧ u ∈ (ker H)ᗮ := by
  have hr' : Tendsto (fun k ↦ (r k : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr
  obtain ⟨φ,b,v,a,hm,hv,ha,hne⟩ := normalized_limit (fun k ↦ (r k:ℂ) • y k)
  have hm' : v ∈ (ker H)ᗮ := (ker H)ᗮ.closed_of_finiteDimensional.mem_of_tendsto hv
    (Eventually.of_forall fun k ↦ (ker H)ᗮ.smul_mem _ ((ker H)ᗮ.smul_mem _ (hy _)))
  have eqn (k) : B (b k • (r (φ k):ℂ) • y (φ k)) = (r (φ k):ℂ) •
      (b k • F x - C (b k • (r (φ k):ℂ) • y (φ k)) - (r (φ k):ℂ) • H (b k • (r (φ k):ℂ) • y (φ k))) := by
    rw [← he (φ k)]
    simp only [map_smul]
    module
  obtain ⟨hB,hC⟩ := leading_relation hs (hr'.comp hm.tendsto_atTop) (fun k ↦ Complex.ofReal_ne_zero.mpr (hn (φ k))) ha hv eqn
  have ha' : a ≠ 0 := by
    intro hz
    have h₂ := hd v hB (h.vanish hm (hz ▸ ha) hv)
    exact hne hz (inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hm' _ h₂))
  have ht : Tendsto (fun k ↦ (r (φ k):ℂ) • y (φ k)) atTop (𝓝 (a⁻¹ • v)) := by
    refine (ha.inv₀ ha' |>.smul hv).congr' ?_
    filter_upwards [ha.eventually_ne ha'] with k hk
    exact inv_smul_smul₀ hk _
  refine ⟨φ,a⁻¹ • v,hm,ht,?_,?_,(ker H)ᗮ.smul_mem _ hm'⟩
  · rw [map_smul,hB,smul_zero]
  · intro x hx
    rw [map_smul,inner_smul_right,hC x hx,inv_mul_cancel_left₀ ha']

end Upq.Hermitian
