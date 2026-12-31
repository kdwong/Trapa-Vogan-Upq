import Upq.Aq.TensorEvaluation

/-! # Compact Frobenius reciprocity after tensoring with a finite module -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

open Representations TensorProduct

namespace Transfer
variable (T : Representations.{0} G.pair) [FiniteDimensional ℂ T.V]
local notation "Tᵛ" => finiteDualModule G.algebraic.separates T
local notation "𝔻" => Module.Dual ℂ T.V
local notation "𝔗" => ambientTensor T

theorem transpose_levi {f : W →ₗ[ℂ] V ⊗[ℂ] 𝔻} (hf : LeviMap a E (together D (dualUnits T a)) f) :
    LeviMap a (together E (G.units T)) D (transpose T f) := by
  constructor
  · intro i z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [add_add_add_comm,hx,hy,add_add_add_comm]
    | tmul w t =>
      have he : G.units T (a.upper i) (a.upper i) t + G.units T (.inr i) (.inr i) t =
          a.units G T (pos i) (pos i) t + a.units G T (neg i) (neg i) t := by
        have ht := congrArg (fun z ↦ T.action z t) (a.paired_axis G i)
        simp only [map_add,LinearMap.add_apply] at ht
        exact ht
      rw [together_apply,together_apply,add_add_add_comm,← add_tmul,← tmul_add,he,map_add,
        transpose_apply,transpose_apply,transpose_apply,hf.paired,map_add,LinearMap.add_apply,
        eval_action,eval_action,map_add]
      abel
  intro i j z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul w t =>
    have he : G.units T (a.extra i) (a.extra j) t = a.units G T (rest i) (rest j) t :=
      congrArg (fun z ↦ T.action z t) (a.extra_extra G i j).symm
    rw [together_apply,map_add,transpose_apply,transpose_apply,transpose_apply,
      hf.residual,eval_action,he,sub_add_cancel]

theorem transpose_onto (A : (W ⊗[ℂ] T.V) →ₗ[ℂ] V) :
    ∃ S : W →ₗ[ℂ] V ⊗[ℂ] 𝔻, transpose T S = A := by
  refine ⟨(eval T V).symm.toLinearMap.comp (TensorProduct.curry A),?_⟩
  refine TensorProduct.ext' fun w t ↦ ?_
  rw [transpose_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem transpose_comp (ev : U →ₗ[ℂ] V) (S : W →ₗ[ℂ] U ⊗[ℂ] 𝔻) (f : W →ₗ[ℂ] V ⊗[ℂ] 𝔻) :
    (ev.rTensor 𝔻).comp S = f ↔ ev.comp (transpose T S) = transpose T f := by
  have h : transpose T ((ev.rTensor 𝔻).comp S) = ev.comp (transpose T S) := by
    refine TensorProduct.ext' fun w t ↦ ?_
    rw [transpose_apply,LinearMap.comp_apply,eval_map,LinearMap.comp_apply,transpose_apply]
  rw [← h]
  exact ⟨fun e ↦ congrArg _ e,transpose_injective T⟩

theorem reciprocity (H : Induced a σ D M) [FiniteDimensional ℂ W] (hr : Compact.Rational E)
    (f : W →ₗ[ℂ] V ⊗[ℂ] 𝔻) (hf : LeviMap a E (together D (dualUnits T a)) f) :
    ∃! S : W →ₗ[ℂ] M.V ⊗[ℂ] 𝔻,
      Compact.Intertwines E (G.units ((𝔗).obj M)) S ∧ (H.ev.rTensor 𝔻).comp S = f := by
  obtain ⟨A,⟨ha,he⟩,hu⟩ := H.compact _ _ (rational_together hr (G.differential_decomposition T).1)
    _ (transpose_levi T hf)
  obtain ⟨S,rfl⟩ := transpose_onto T A
  refine ⟨S,⟨(equivariant T (M := M)).mpr ha,(transpose_comp T _ _ _).mpr he⟩,?_⟩
  rintro B ⟨hb,hB⟩
  exact transpose_injective T (hu _ ⟨(equivariant T (M := M)).mp hb,
    (transpose_comp T _ _ _).mp hB⟩)

end Transfer


end Upq.Aq.Pf.Isotropic
end
