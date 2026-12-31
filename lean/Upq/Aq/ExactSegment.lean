import Upq.Aq.SeriesExact

/-! # Composition classes of a five-term exact sequence -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}
  {W X Y Z U V : Representations.{0} G.pair} {A B C : Virtual G}

namespace Series

theorem zero_iff (h : Series G X A) : A = 0 ↔ Subsingleton X.V := by
  refine ⟨?_,h.trivial⟩
  intro he
  cases h with
  | nil hz => exact hz
  | cons T _ _ _ _ _ h =>
    have hn := h.nonneg
    have hle : singletonClass G T ≤ _ := le_add_of_nonneg_left hn
    rw [he] at hle
    have := hle (Quot.mk _ T)
    simp [singletonClass] at this

private theorem onto_kernel (i : W ⟶ X) (g : X ⟶ Z)
    (h : LinearMap.range (linearMap i) = LinearMap.ker (linearMap g)) :
    ∃ f : W ⟶ (linearKernel g).asGK, Function.Surjective (linearMap f) ∧
      LinearMap.ker (linearMap f) = LinearMap.ker (linearMap i) := by
  obtain ⟨f,hf⟩ := exists_factor_of_range_le (kernelInclusion g) (kernelInclusion_injective g)
    i (by rw [range_kernelInclusion,h])
  have e (w) : linearMap (kernelInclusion g) (linearMap f w) = linearMap i w :=
    DFunLike.congr_fun (congrArg linearMap hf) w
  refine ⟨f,?_,?_⟩
  · intro k
    have hk : linearMap (kernelInclusion g) k ∈ (linearMap i).range := by
      rw [h,← range_kernelInclusion]
      exact ⟨k,rfl⟩
    obtain ⟨w,hw⟩ := hk
    exact ⟨w,kernelInclusion_injective g ((e w).trans hw)⟩
  ext w
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← e,← map_zero (linearMap (kernelInclusion g))]
  exact (kernelInclusion_injective g).eq_iff.symm

theorem kernel_cokernel (hX : Series G X A) (hZ : Series G Z C) (g : X ⟶ Z) :
    ∃ D, Series G (linearImage g).quotientGK D ∧ Series G (linearKernel g).asGK (A - C + D) := by
  let f := cokernelProjection g
  obtain ⟨M,D,hM,hD,rfl⟩ := (ExactPair.kernel f (cokernelProjection_surjective g)).cut hZ
  obtain ⟨i,hi,he⟩ := onto_kernel g f (ker_cokernelProjection g).symm
  have s : ExactPair (kernelInclusion g) i :=
    ⟨kernelInclusion_injective _,hi,(range_kernelInclusion g).trans he.symm⟩
  refine ⟨D,hD,?_⟩
  rw [show A - (M + D) + D = A - M by abel]
  exact (s.extension hM).mp hX

/-- In an exact sequence U → V → W → X → Z the class of W is
the sum of the first cokernel and the last kernel. -/
theorem segment {p : U ⟶ V} {d : V ⟶ W} {i : W ⟶ X} {g : X ⟶ Z}
    (h₁ : (linearMap p).range = (linearMap d).ker)
    (h₂ : (linearMap d).range = (linearMap i).ker)
    (h₃ : (linearMap i).range = (linearMap g).ker)
    (hA : Series G (linearImage p).quotientGK A) (hC : Series G (linearKernel g).asGK C) :
    Series G W (A + C) := by
  obtain ⟨f,hf,hk⟩ := onto_kernel i g h₃
  let q := cokernelProjection p
  have he : (linearMap q).ker = (linearMap d).ker := (ker_cokernelProjection p).trans h₁
  obtain ⟨j,hj⟩ := exists_factor_of_kernel_le q (cokernelProjection_surjective p) d he.le
  have e (x) : linearMap j (linearMap q x) = linearMap d x :=
    DFunLike.congr_fun (congrArg linearMap hj) x
  have hs : ExactPair j f := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_),hf,?_⟩
    · intro y hy
      obtain ⟨x,rfl⟩ := cokernelProjection_surjective p y
      change linearMap q x = 0
      rw [← LinearMap.mem_ker,he,LinearMap.mem_ker,← e]
      exact hy
    · rw [hk,← h₂,← hj,linearMap_comp,LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (cokernelProjection_surjective p),Submodule.map_top]
  exact hs.add hA hC

theorem first {i : W ⟶ X} {g : X ⟶ Z} (hi : Function.Injective (linearMap i))
    (h : (linearMap i).range = (linearMap g).ker)
    (hC : Series G (linearKernel g).asGK C) : Series G W C := by
  obtain ⟨f,hf,he⟩ := onto_kernel i g h
  exact hC.of_iso (isoOfBijective f ⟨LinearMap.ker_eq_bot.mp (he.trans
    (LinearMap.ker_eq_bot.mpr hi)),hf⟩)

end Series

end Upq.Aq.Pf
end
