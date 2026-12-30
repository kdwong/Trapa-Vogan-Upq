import ClassicalFPP.ClassicalGroup
import ClassicalFPP.SeparatingPointRestriction
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open scoped TensorProduct
open scoped Manifold ContDiff

namespace ClassicalFPP

variable {A₀ J : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]

@[simp] theorem complexPoint_tmul (p : A₀ →ₐ[ℝ] ℝ) (z : ℂ) (a : A₀) :
    complexPoint A₀ p (z ⊗ₜ[ℝ] a) = z * (p a : ℂ) := rfl

namespace RationalComodule

private theorem complexification_parts (x : ℂ ⊗[ℝ] A₀) :
    ∃ a b : A₀, x = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul z a =>
    refine ⟨z.re • a, z.im • a, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    simp [Algebra.smul_def]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add, add_add_add_comm]⟩

/-- Real regular functions are separated precisely when their complexifications are separated. -/
theorem complexPointFamily_separating_iff (p : J → A₀ →ₐ[ℝ] ℝ) :
    SeparatingPointFamily (fun j ↦ complexPoint A₀ (p j)) ↔
      ∀ a b : A₀, (∀ j, p j a = p j b) → a = b := by
  constructor
  · intro h a b hab
    have ht : (1 : ℂ) ⊗ₜ[ℝ] a = (1 : ℂ) ⊗ₜ[ℝ] b :=
      h _ _ (fun j ↦ by simp only [complexPoint_tmul, hab j])
    have he := congrArg (fun t : ℂ ⊗[ℝ] A₀ ↦
      TensorProduct.lid ℝ A₀ (TensorProduct.map Complex.reCLM.toLinearMap (LinearMap.id) t)) ht
    simpa using he
  · intro h a b hab
    obtain ⟨r, s, hrs⟩ := complexification_parts (a - b)
    have hz (j : J) : (p j r : ℂ) + Complex.I * (p j s : ℂ) = 0 := by
      have he : complexPoint A₀ (p j) (a - b) = 0 := by
        rw [map_sub, hab j, sub_self]
      simpa only [hrs, map_add, complexPoint_tmul, one_mul] using he
    have hr : r = 0 := h r 0 (fun j ↦ by
      simpa [Complex.mul_re] using congrArg Complex.re (hz j))
    have hs : s = 0 := h s 0 (fun j ↦ by
      simpa [Complex.mul_im] using congrArg Complex.im (hz j))
    apply sub_eq_zero.mp
    simpa only [hr, hs, TensorProduct.tmul_zero, add_zero] using hrs

/-- Continuity of real regular evaluations implies continuity of every complexified evaluation. -/
theorem continuous_complexPointFamily [TopologicalSpace J] (p : J → A₀ →ₐ[ℝ] ℝ)
    (hp : ∀ a, Continuous fun j ↦ p j a) (x : ℂ ⊗[ℝ] A₀) :
    Continuous fun j ↦ complexPoint A₀ (p j) x := by
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : J ↦ (0 : ℂ))
  | add x y hx hy =>
    apply (hx.add hy).congr
    intro j
    exact (map_add (complexPoint A₀ (p j)) x y).symm
  | tmul z a =>
    apply (continuous_const.mul (Complex.continuous_ofReal.comp (hp a))).congr
    intro j
    exact (complexPoint_tmul (p j) z a).symm

/-- Smoothness of real regular evaluations is preserved by complexification. -/
theorem contMDiff_complexPointFamily
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace J] [ChartedSpace H J]
    (p : J → A₀ →ₐ[ℝ] ℝ)
    (hp : ∀ a, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun j ↦ p j a)) (x : ℂ ⊗[ℝ] A₀) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun j ↦ complexPoint A₀ (p j) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun _ : J ↦ (0 : ℂ)))
  | add x y hx hy =>
    apply (hx.add hy).congr
    intro j
    exact map_add (complexPoint A₀ (p j)) x y
  | tmul z a =>
    let L : ℝ →L[ℝ] ℂ := z • Complex.ofRealCLM
    apply (L.contMDiff.comp (hp a)).congr
    intro j
    exact complexPoint_tmul (p j) z a

end RationalComodule
end ClassicalFPP
