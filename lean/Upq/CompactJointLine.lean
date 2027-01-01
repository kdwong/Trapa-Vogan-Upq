import Upq.CompactJointTops

/-! # A joint highest line determines a tensor product -/

noncomputable section
open ClassicalFPP Submodule
open scoped TensorProduct
namespace Upq.Compact
variable {p q : ℕ} {V W Y : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] {E : Action p q V}
  {F : Action p q W} {U R : Action p q Y}

namespace Split

theorem Mutual.range_stable {T : V →ₗ[ℂ] W →ₗ[ℂ] Y}
    (ht : ∀ w, Intertwines E U (T.flip w)) :
    Stable U (LinearMap.range (TensorProduct.lift T)) := by
  rintro i j hij _ ⟨z,rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact zero_mem _
  | tmul x w =>
    exact ⟨E i j x ⊗ₜ[ℂ] w,ht w ⟨(i,j),hij⟩ x⟩
  | add _ _ hx hy =>
    rw [map_add,map_add]
    exact add_mem hx hy

/-- A common eigenvector for the two upper triangular subalgebras
is determined by one evaluation, and its weights are prescribed. -/
def JointLine (U R : Action p q Y) (S : Submodule ℂ Y) (μ ν : Dominant p q) : Prop :=
  S ≠ ⊥ ∧ ∃ e : Y →ₗ[ℂ] ℂ, ∀ κ δ, ∀ y ∈ S, y ∈ highest U κ → y ∈ highest R δ →
    y ≠ 0 → κ = μ ∧ δ = ν ∧ e y ≠ 0

theorem JointLine.vector {μ ν : Dominant p q} {S : Submodule ℂ Y}
    (h : JointLine U R S μ ν) (hu : Rational U) (hr : Rational R) (hc : Mutual U R)
    (hs : Stable U S) (hs' : Stable R S) :
    ∃ y ∈ S ⊓ highest U μ, y ∈ highest R ν ∧ y ≠ 0 ∧
      ∀ κ δ, ∀ z ∈ S, z ∈ highest U κ → z ∈ highest R δ →
        z = 0 ∨ (κ = μ ∧ ∃ c : ℂ, z = c • y) := by
  obtain ⟨κ,x,hx,hk,hn⟩ := top_exists hu hs h.1
  obtain ⟨δ,y,⟨hy,hu'⟩,hr',hne⟩ := top_exists hr (hc.stable κ S hs')
    ((Submodule.ne_bot_iff _).mpr ⟨x,⟨hx,hk⟩,hn⟩)
  obtain ⟨_,e,he⟩ := h
  obtain ⟨rfl,rfl,he'⟩ := he κ δ y hy hu' hr' hne
  refine ⟨y,⟨hy,hu'⟩,hr',hne,?_⟩
  intro γ θ z hz hz' hz''
  by_cases ht : z = 0
  · exact Or.inl ht
  obtain ⟨rfl,rfl,_⟩ := he γ θ z hz hz' hz'' ht
  let c := e z / e y
  refine Or.inr ⟨rfl,c,sub_eq_zero.mp ?_⟩
  by_contra h₀
  exact (he _ _ _ (S.sub_mem hz (S.smul_mem c hy)) ((highest _ _).sub_mem hz'
    ((highest _ _).smul_mem c hu')) ((highest _ _).sub_mem hz''
    ((highest _ _).smul_mem c hr')) h₀).2.2 (by simp [c,he'])

theorem JointLine.tensor {μ ν : Dominant p q} {S : Submodule ℂ Y}
    (h : JointLine U R S μ ν) (hu : Rational U) (hr : Rational R) (hc : Mutual U R)
    (hs : Stable U S) (hs' : Stable R S)
    (he : Rational E) (hf : Rational F)
    (v : V) (hv : v ∈ highest E μ) (hn : v ≠ 0) (hcv : Cyclic E v)
    (w : W) (hw : w ∈ highest F ν) (hm : w ≠ 0) (hcw : Cyclic F w) :
    ∃ T : V →ₗ[ℂ] W →ₗ[ℂ] Y, (∀ z, Intertwines E U (T.flip z)) ∧
      (∀ z, Intertwines F R (T z)) ∧ LinearMap.range (TensorProduct.lift T) = S ∧ T v w ≠ 0 := by
  obtain ⟨y,hy,ht,hy',line⟩ := h.vector hu hr hc hs hs'
  obtain ⟨f,hf',heq⟩ := interpolate hf hr hw hm ht
  have hfr := hcw.image hf' (hc.stable μ S hs') (heq ▸ hy)
  obtain ⟨T,hT,eq⟩ := interpolate_family he hu hv hn hcv f
    (fun z ↦ (hfr (LinearMap.mem_range_self f z)).2)
  have hT' := hc.second hT hcv (by rwa [eq] : Intertwines F R (T v))
  let M := LinearMap.range (TensorProduct.lift T)
  have hM : Stable U M := Mutual.range_stable hT
  have hm' : ∀ z, LinearMap.range (T.flip z) ≤ S :=
    fun z ↦ hcv.image (hT z) hs (by
      rw [LinearMap.flip_apply,eq]
      exact (hfr (LinearMap.mem_range_self f z)).1)
  refine ⟨T,hT,hT',le_antisymm ?_ ?_,by rwa [eq,heq]⟩
  · rintro _ ⟨z,rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x z => exact hm' z (LinearMap.mem_range_self _ x)
    | add _ _ hx hz => rw [map_add]; exact add_mem hx hz
  · have hsub : LinearMap.range f ≤ M := by
      rintro _ ⟨z,rfl⟩
      exact ⟨v ⊗ₜ[ℂ] z, by rw [TensorProduct.lift.tmul,eq]⟩
    apply le_of_tops hu hs hM
    intro κ x hx hk
    have hsκ := hc.stable κ S hs'
    suffices S ⊓ highest U κ ≤ LinearMap.range f from hsub (this ⟨hx,hk⟩)
    apply le_of_tops hr hsκ
    · rintro i j hij _ ⟨z,rfl⟩
      exact ⟨F i j z,hf' ⟨(i,j),hij⟩ z⟩
    rintro δ z ⟨hz,hz'⟩ hz''
    rcases line κ δ z hz hz' hz'' with rfl | ⟨_,c,rfl⟩
    · exact zero_mem _
    exact (LinearMap.range f).smul_mem c ⟨w,heq⟩

end Split
end Upq.Compact
end
