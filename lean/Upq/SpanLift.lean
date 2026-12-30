import Upq.MarkedLift

/-! # Linear combinations of lifted trace products -/

noncomputable section
namespace Upq.Kernel
open TensorPair
variable {p q n : ℕ}

theorem marked_add (A B : Array p q) :
    marked (PBW.top n (A+B)) = marked (PBW.top n A) + marked (PBW.top n B) := by
  funext X Y Z
  have he : PBW.top n (A+B) X = PBW.top n A X + PBW.top n B X := by
    funext i j l k
    simp [PBW.top]
  simp only [marked, he, act_add, mul_add, Matrix.trace_add, Pi.add_apply]

theorem marked_smul (c : ℂ) (A : Array p q) :
    marked (PBW.top n (c • A)) = c • marked (PBW.top n A) := by
  funext X Y Z
  have he : PBW.top n (c • A) X = c • PBW.top n A X := by
    funext i j l k
    simp [PBW.top]
  have hs : act (c • PBW.top n A X) Z = c • act (PBW.top n A X) Z := by
    ext i j
    simp only [act, Matrix.of_apply, evaluate_smul, LinearMap.smul_apply,
      Pi.smul_apply, Matrix.smul_apply]
  simp only [marked, he, hs, Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply]

theorem marked_zero : marked (PBW.top n (0 : Array p q)) = 0 := by
  have h := marked_smul (n := n) 0 (0 : Array p q)
  simpa only [zero_smul] using h

end Upq.Kernel

namespace Upq.Datum
open Upq.Kernel TensorPair Upq.Compact
variable {D : Datum} {δ : D.Weight} {v : D.ArraySpace} {n : ℕ}

theorem realize_span (hδ : highest D.unitAction δ = ⊥) (hv : v ∈ D.component δ D.τ)
    (hv0 : v ≠ 0) (hl : Module.finrank ℂ (D.component δ D.τ) = 1)
    {F : Triple D.p D.q ℂ} (hf : F ∈ Submodule.span ℂ {G | Traces n 1 1 G}) :
    D.Realized v n F := by
  induction hf using Submodule.span_induction with
  | mem F hF =>
    exact realize_normal hδ hv hv0 hl (Traces.normal hF le_rfl le_rfl)
  | zero =>
    refine ⟨0, ?_, fun _ _ _ _ ↦ (PBW.level n).zero_mem, marked_zero, ?_⟩
    · intro a b _
      exact LinearMap.map_zero _
    · rw [evaluate_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
  | add F G _ _ ih ik =>
    obtain ⟨A,ha,hA,rfl,hx⟩ := ih
    obtain ⟨B,hb,hB,rfl,hy⟩ := ik
    refine ⟨A+B, ?_, hA.add hB, marked_add _ _, ?_⟩
    · intro a b hab
      rw [LinearMap.map_add, ha a b hab, hb a b hab, add_zero]
    · rw [evaluate_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hx hy
  | smul c F _ ih =>
    obtain ⟨A,ha,hA,rfl,hx⟩ := ih
    refine ⟨c • A, ?_, fun i j l k ↦ Submodule.smul_mem _ c (hA i j l k),
      marked_smul _ _, ?_⟩
    · intro a b hab
      rw [LinearMap.map_smul, ha a b hab, smul_zero]
    · rw [evaluate_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ c hx

end Upq.Datum
