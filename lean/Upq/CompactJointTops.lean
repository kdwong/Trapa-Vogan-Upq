import Upq.CompactTensorEvaluation

/-! # Generation and interpolation for two commuting compact actions -/

noncomputable section
open ClassicalFPP Submodule
open scoped TensorProduct
namespace Upq.Compact
variable {p q : ℕ} {V W Y : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Y] [Module ℂ Y] {E : Action p q V}
  {F : Action p q W} {U R : Action p q Y}

namespace Split

theorem le_of_tops (hr : Rational E) {S T : Submodule ℂ V}
    (hs : Stable E S) (ht : Stable E T)
    (h : ∀ μ, ∀ x ∈ S, x ∈ highest E μ → x ∈ T) : S ≤ T := by
  refine (span_all hr hs).trans (span_le.mpr ?_)
  rintro x ⟨μ,_,r,hx⟩
  induction hx with
  | top hx hy => exact h μ _ hx hy
  | lower he _ _ ih => exact ht _ _ (same_row he).symm _ ih

theorem Cyclic.ext {v : V} (hc : Cyclic E v) {f g : V →ₗ[ℂ] Y}
    (hf : Intertwines E U f) (hg : Intertwines E U g) (he : f v = g v) : f = g := by
  let K := LinearMap.ker (f-g)
  have hK : K = ⊤ := by
    apply hc
    · intro i j h x hx
      simp only [K,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero] at hx ⊢
      rw [hf ⟨(i,j),h⟩,hg ⟨(i,j),h⟩,hx]
    · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp hK)

theorem Cyclic.image {v : V} (hc : Cyclic E v) {f : V →ₗ[ℂ] Y} (hf : Intertwines E U f)
    {S : Submodule ℂ Y} (hs : Stable U S) (he : f v ∈ S) :
    LinearMap.range f ≤ S :=
  LinearMap.range_le_iff_comap.mpr (hc _ (hf.comap_stable hs) he)

/-- The linear family of compact intertwiners, prescribed on the highest line. -/
theorem interpolate_family (he : Rational E) (hu : Rational U) {μ : Dominant p q}
    {v : V} (hv : v ∈ highest E μ) (hn : v ≠ 0) (hc : Cyclic E v)
    (f : W →ₗ[ℂ] Y) (hf : ∀ w, f w ∈ highest U μ) :
    ∃ T : V →ₗ[ℂ] W →ₗ[ℂ] Y, (∀ w, Intertwines E U (T.flip w)) ∧ T v = f := by
  choose g hg h using fun w ↦ interpolate he hu hv hn (hf w)
  let L : W →ₗ[ℂ] V →ₗ[ℂ] Y :=
    { toFun := g
      map_add' := fun x y ↦ hc.ext (hg _) ((hg x).add (hg y)) (by simp [h])
      map_smul' := fun c x ↦ hc.ext (hg _) ((BalancedTensor.intertwiners _ _).smul_mem c (hg x))
        (by simp [h]) }
  exact ⟨L.flip,hg,LinearMap.ext h⟩

def Mutual (U R : Action p q Y) : Prop :=
  ∀ i j, sign i = sign j → Intertwines U U (R i j)

theorem Mutual.symm (h : Mutual U R) : Mutual R U := by
  rintro i j hij ⟨⟨k,l⟩,hkl⟩ y
  exact (h _ _ hkl ⟨(i,j),hij⟩ y).symm

theorem Mutual.stable (h : Mutual U R) (μ : Dominant p q) (S : Submodule ℂ Y)
    (hs : Stable R S) : Stable R (S ⊓ highest U μ) :=
  fun i j hij y hy ↦ ⟨hs i j hij y hy.1,(h i j hij).map_highest hy.2⟩

theorem Mutual.second (h : Mutual U R) {T : V →ₗ[ℂ] W →ₗ[ℂ] Y}
    (ht : ∀ w, Intertwines E U (T.flip w)) {v : V} (hc : Cyclic E v)
    (hf : Intertwines F R (T v)) (x : V) : Intertwines F R (T x) := by
  rintro ⟨⟨i,j⟩,hij⟩ w
  exact LinearMap.congr_fun
    (hc.ext (ht (F i j w)) ((h i j hij).comp (ht w)) (hf ⟨(i,j),hij⟩ w)) x

end Split
end Upq.Compact
end
