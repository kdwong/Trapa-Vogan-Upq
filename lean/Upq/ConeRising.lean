import Upq.ConeMixed
import Upq.ConeScales

/-! # Intertwining the noncompact column -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

variable {Y : Fin (d+1) → End ℂ V} {f g : V →ₗ[ℂ] ℂ}
  {u : ℕ → ℕ → ℂ} {b : ℤ} {t : ℝ}

/-- The equation on the column at exponent c. -/
def Rising (X : Fin (d+1) → Fin (d+1) → End ℂ V)
    (Y : Fin (d+1) → End ℂ V) (c : ℂ) (f : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ i x, f (Y i x) = f (X i 0 x) + if i = 0 then c * f x else 0

theorem Rising.collect_eq {c} (h : Rising X Y c f) (v : Fin (d+1) → V) :
    f (collect Y v) = f (coupled X v 0) + c * f (v 0) := by
  simp only [collect_apply,coupled_apply,map_sum,h _ _,sum_add_distrib,
    sum_ite_eq',mem_univ,if_true]

namespace Scales
variable (hg : Scales X f u g) (hc : CompactAction X B) (hf : Fixed X f)
  (hu : Solution d b t u) (hy : Column X Y)
  (hr : Rising X Y (minusHalf d b + t : ℝ) f)
include hg hc hf hu hy hr

private theorem weight [FiniteDimensional ℂ S] (hs : Stable X S) (h : Scalar X S m z)
    {v : Fin (d+1) → V} (hv : ∀ i, v i ∈ S) (ha : coupled X v = a • v) :
    g (collect Y v) = g (coupled X v 0) + ((minusHalf d b - t : ℝ) : ℂ) * g (v 0) := by
  rw [hg _ _ _ (hy.trace_collect h hv) (hy.quad_collect h hv ha),hr.collect_eq,
    ha,Pi.smul_apply,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hg.on_scalar h (hv 0)]
  by_cases hn : f (v 0) = 0
  · simp only [hn,mul_zero,add_zero]
  rw [← add_mul,← add_mul,← mul_assoc,hf.step hc hs h hv ha hn hu]
  ring

theorem rising : Rising X Y (minusHalf d b - t : ℝ) g := by
  let c : ℂ := ((minusHalf d b - t : ℝ) : ℂ)
  let π : (Fin (d+1) → V) →ₗ[ℂ] V := LinearMap.proj 0
  let D := g.comp (collect Y) - g.comp (π.comp (coupled X)) - c • g.comp π
  intro i x
  have H : Pi.single i x ∈ LinearMap.ker D := by
    let L : V →ₗ[ℂ] (Fin (d+1) → V) := LinearMap.single ℂ (fun _ ↦ V) i
    suffices h : (⊤ : Submodule ℂ V) ≤ (LinearMap.ker D).comap L from
      h (show x ∈ (⊤ : Submodule ℂ V) from True.intro)
    refine hc.induction (S := ⊤) (fun _ _ _ _ ↦ True.intro) _ ?_
    intro W _ _ hs m z h y hy'
    refine hc.coupled_span hs (LinearMap.ker D) ?_ (Pi.single i y) ?_
    · intro w hw a ha
      change g (collect Y w) - g (coupled X w 0) - c * g (w 0) = 0
      rw [hg.weight hc hf hu hy hr hs h hw ha,add_sub_cancel_left,sub_self]
    intro j
    by_cases he : j = i
    · simpa [he] using hy'
    rw [Pi.single_eq_of_ne he]
    exact W.zero_mem
  have e : g (collect Y (Pi.single i x)) - g (coupled X (Pi.single i x) 0) -
      c * g ((Pi.single i x : Fin (d+1) → V) 0) = 0 := H
  replace e := sub_eq_iff_eq_add'.mp (sub_eq_zero.mp e)
  have h₁ (Z : Fin (d+1) → End ℂ V) :
      ∑ j, Z j ((Pi.single i x : Fin (d+1) → V) j) = Z i x := by
    rw [sum_eq_single i,Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,map_zero]
    simp
  rw [collect_apply,coupled_apply,h₁,h₁ (fun j ↦ X j 0)] at e
  by_cases hi : i = 0
  · simpa [hi,c] using e
  simpa only [Pi.single_eq_of_ne (Ne.symm hi),map_zero,mul_zero,if_neg hi] using e

end Scales
end Upq.Angular.Cone
end
