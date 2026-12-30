import Upq.FirstZero

/-! # Continuation of a positive form with constant radical on the open interval -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem continuation (B : ℝ → Module.End ℂ V)
    (hc : Continuous (fun p : ℝ × V ↦ B p.1 p.2))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (B t).IsSymmetric)
    (h₀ : (B 0).IsPositive) (hk : ∀ t ∈ Icc (0 : ℝ) 1, ker (B 0) ≤ ker (B t))
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, ker (B t) ≤ ker (B 0)) :
    (B 1).IsPositive := by
  let N := ker (B 0)
  let q : ℝ → V → ℝ := fun t x ↦ (⟪B t x,x⟫_ℂ).re
  have hq : Continuous (fun p : ℝ × V ↦ q p.1 p.2) :=
    Complex.continuous_re.comp (hc.inner continuous_snd)
  have hp (v : V) (hv : v ∈ directions N) : 0 < q 0 v :=
    lt_of_le_of_ne (h₀.2 v) fun h ↦ direction_not_mem hv (null h₀ h.symm)
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨hs 1 h₁,fun x ↦ ?_⟩
  by_contra! hn
  obtain ⟨u,hu,he⟩ := negative_direction (hs 1 h₁) (hk 1 h₁) hn
  obtain ⟨t,ht,hpos,v,hv,hz⟩ := first_zero (compact_directions N) hq hp hu he
  have ht' : t ∈ Icc 0 1 := ⟨ht.1.le,ht.2.le⟩
  have hm : (B t).IsPositive := by
    refine ⟨hs t ht',fun y ↦ ?_⟩
    by_contra! hneg
    obtain ⟨w,hw,hlt⟩ := negative_direction (hs t ht') (hk t ht') hneg
    exact (hpos w hw).not_gt hlt
  exact direction_not_mem hv (hr t ht (null hm hz))

end Upq.Hermitian
