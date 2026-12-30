import Upq.InvolutionProduct

/-! # Descent of continuous operator families to a Gram quotient -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}
variable {H : Module.End ℂ V} {N K : Module.End ℂ W} {D : ℝ → Module.End ℂ W}

theorem transfer_continuous (hs : Function.Surjective F) (he : ∀ t x, D t (F x) = F (B t x))
    (hc : Continuous fun p : ℝ × V ↦ B p.1 p.2) :
    Continuous fun p : ℝ × W ↦ D p.1 p.2 := by
  obtain ⟨f,hf⟩ := F.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  have hi (x : W) : F (f x) = x := LinearMap.congr_fun hf x
  have hh : (fun p : ℝ × W ↦ D p.1 p.2) = fun p ↦ F (B p.1 (f p.2)) := by
    funext p
    rw [← he,hi]
  rw [hh]
  exact F.continuous_of_finiteDimensional.comp (hc.comp
    (continuous_fst.prodMk (f.continuous_of_finiteDimensional.comp continuous_snd)))

theorem transfer_injective (hs : Function.Surjective F) (he : ∀ x, N (F x) = F (M x))
    (hi : Function.Injective M) : Function.Injective N := by
  apply LinearMap.injective_iff_surjective.mpr
  intro x
  obtain ⟨v,rfl⟩ := hs x
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective hi v
  exact ⟨F w,he w⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem transfer_positive (hs : Function.Surjective F)
    (hf : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪H x,y⟫_ℂ) (he : ∀ x, N (F x) = F (M x))
    (hn : N.IsSymmetric) (hm : (H*M).IsPositive) : N.IsPositive := by
  refine ⟨hn,fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := hs x
  rw [he,hf]
  exact hm.2 y

end Upq.Hermitian
