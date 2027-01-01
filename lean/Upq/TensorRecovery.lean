import Upq.OscillatorContraction
import Upq.OscillatorActions

/-! # Recovery of a tensor from its contractions -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Stage
variable (F : Stage S r s)
variable {U W : Submodule ℂ F.E.Y} {z : F.J.B.V}

theorem tensors_mono (h : U ≤ W) : F.tensors U ≤ F.tensors W := by
  refine span_mono ?_
  rintro _ ⟨u,hu,x,rfl⟩
  exact ⟨u,h hu,x,rfl⟩

theorem expand {n : ℕ} (b : Sesqui.Frame (F.E.ω 1) U n) (hz : z ∈ F.tensors U) :
    ∑ i, F.E.pure (b.e i) (F.E.contraction z (b.e i)) = z := by
  induction hz using span_induction with
  | mem v hv =>
    obtain ⟨u,hu,x,rfl⟩ := hv
    simp only [F.E.contraction_pure,map_smulₛₗ,F.E.metric_symm.eq]
    have he := congrArg (F.E.pure.flip x) (b.expand u hu)
    simp only [map_sum,map_smul,LinearMap.flip_apply] at he
    exact he
  | zero => simp
  | add _ _ _ _ hx hy =>
    simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib,hx,hy]
  | smul c _ _ hx =>
    simp only [map_smulₛₗ,LinearMap.smul_apply,starRingEnd_self_apply,← Finset.smul_sum,hx]

theorem on_tensors (hp : (F.E.ω 1).Positive) (hz : z ∈ F.tensors U)
    (he : ∀ u ∈ U, F.E.contraction z u = 0) : z = 0 := by
  have h : ∃ W : Submodule ℂ F.E.Y, FiniteDimensional ℂ W ∧ W ≤ U ∧ z ∈ F.tensors W := by
    clear he
    induction hz using span_induction with
    | mem w hw =>
      obtain ⟨u,hu,x,rfl⟩ := hw
      exact ⟨ℂ ∙ u,inferInstance,(span_singleton_le_iff_mem _ _).mpr hu,
        subset_span ⟨u,mem_span_singleton_self _,x,rfl⟩⟩
    | zero => exact ⟨⊥,inferInstance,bot_le,zero_mem _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨M,hm,hM,hx⟩ := hx
      obtain ⟨N,hn,hN,hy⟩ := hy
      exact ⟨M ⊔ N,inferInstance,sup_le hM hN,add_mem (F.tensors_mono le_sup_left hx)
        (F.tensors_mono le_sup_right hy)⟩
    | smul c _ _ hx =>
      obtain ⟨M,hm,hM,hx⟩ := hx
      exact ⟨M,hm,hM,smul_mem _ c hx⟩
  obtain ⟨W,hw,hle,hz⟩ := h
  let b := Sesqui.frame F.E.metric_symm hp W rfl
  rw [← F.expand b hz]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [he _ (hle (b.mem i)),map_zero]

theorem contraction_injective (hp : (F.E.ω 1).Positive) : Function.Injective F.E.contraction := by
  intro u v he
  apply sub_eq_zero.mp
  apply F.on_tensors hp (U := ⊤)
  · refine (show (⊤ : Submodule ℂ F.J.B.V) ≤ F.tensors ⊤ from F.E.span.trans ?_) trivial
    simp [tensors]
  intro x _
  rw [map_sub,he,sub_self,LinearMap.zero_apply]

end Stage
end Upq.Oscillator
end
