import Upq.ConeRising

/-! # The contragredient column -/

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

def dual (X : Fin (d+1) → Fin (d+1) → End ℂ V) (i j : Fin (d+1)) := -X j i

theorem CompactAction.dual_action (hc : CompactAction X B) :
    CompactAction (dual X) B where
  bracket i j k l v := by
    simp only [dual,LinearMap.neg_apply,map_neg,neg_neg]
    rw [hc.bracket,sub_eq_neg_add,sub_eq_neg_add]
    by_cases h : i = l <;> by_cases h' : j = k <;> simp [h,h',eq_comm]
    abel
  adj i j x y := by
    simp only [dual,LinearMap.neg_apply,map_neg,hc.adj]
  finite x := by
    obtain ⟨W,h,h',hf⟩ := hc.finite x
    exact ⟨W,h,fun i j v hv ↦ W.neg_mem (h' j i v hv),hf⟩

theorem Fixed.dual_fixed (hf : Fixed X f) : Fixed (dual X) f :=
  fun i j v ↦ by rw [dual,LinearMap.neg_apply,map_neg,hf j i,neg_zero]

theorem Scales.dual_scales (hg : Scales X f u g) :
    Scales (dual X) f (fun i j ↦ u j i) g := by
  intro m z v ht hq
  have ht' : tr X v = (-m) • v := by
    simp only [tr_apply,dual,LinearMap.neg_apply,sum_neg_distrib] at ht
    rw [tr_apply,neg_smul,← ht,neg_neg]
  have hq' : quad X v = z • v := by
    simp only [quad_apply,dual,LinearMap.neg_apply,map_neg,neg_neg] at hq
    rw [quad_apply,sum_comm]; exact hq
  rw [hg _ _ _ ht' hq',← flip d u (-m) z,neg_neg]

theorem reverse_solution (hu : Solution d b t u) :
    Solution d (-b) t (fun i j ↦ u j i) := by
  refine ⟨?_,fun i j ↦ ?_,fun i j ↦ ?_⟩
  · obtain ⟨k,l,h,he⟩ := hu.nonzero
    exact ⟨l,k,by unfold allowed at *; omega,he⟩
  · simpa [minusHalf,plusHalf] using hu.right j i
  simpa [minusHalf,plusHalf,sub_eq_add_neg] using hu.left j i

theorem Scales.falling (hg : Scales X f u g) (hc : CompactAction X B) (hf : Fixed X f)
    (hu : Solution d b t u) (hy : Column (dual X) Y)
    (hr : Rising (dual X) Y (plusHalf d b + t : ℝ) f) :
    Rising (dual X) Y (plusHalf d b - t : ℝ) g := by
  have e : plusHalf d b = minusHalf d (-b) := by simp [plusHalf,minusHalf]
  rw [e] at hr ⊢
  exact hg.dual_scales.rising hc.dual_action hf.dual_fixed (reverse_solution hu) hy hr

end Upq.Angular.Cone
end
