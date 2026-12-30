import Upq.VectorCovectors

/-! # Lifting the generators on the annihilator of the upper block -/

noncomputable section
open Finset
namespace Upq.Kernel
variable {p n m r : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V}
    {ρ : UEA p n →ₐ[ℂ] Module.End ℂ V}

/-- Stability under the two sets of nonscalar entries of (31). -/
structure CoefficientsStable (E : Compact.Action p n V) (M : Submodule ℂ V) : Prop where
  lower : ∀ i j, ∀ x ∈ M, Axes.D E i j x ∈ M
  pair : ∀ i j, ∀ x ∈ M, CB E i j x ∈ M

theorem Contracted.lift {f : Mat p n → ℂ} (hf : Contracted r f)
    (hs : CoefficientsStable (units ρ) S) :
    ∃ u ∈ PBW.level r, PBW.symbol r u = f ∧ ∀ x ∈ S, ρ u x ∈ S := by
  induction hf with
  | scalar c =>
    exact ⟨_,PBW.scalar c,funext (PBW.scalar_symbol c),fun x hx ↦ by
      rw [AlgHom.commutes,Module.algebraMap_end_apply]
      exact S.smul_mem _ hx⟩
  | zero d =>
    exact ⟨0,Submodule.zero_mem _,map_zero _,fun x _ ↦ by
      rw [map_zero,LinearMap.zero_apply]; exact S.zero_mem⟩
  | lower i j =>
    exact ⟨_,PBW.unit (.inr i) (.inr j),funext (PBW.unit_symbol _ _),hs.lower i j⟩
  | pair i j =>
    let u := ∑ a : Fin p, e (.inr i) (.inl a) * e (.inl a) (.inr j)
    refine ⟨u,Submodule.sum_mem _ (fun a _ ↦ PBW.mul (PBW.unit _ _) (PBW.unit _ _)),?_,?_⟩
    · funext X
      unfold u
      rw [map_sum,Finset.sum_apply]
      apply sum_congr rfl
      intro a _
      rw [PBW.mul_symbol (PBW.unit _ _) (PBW.unit _ _),PBW.unit_symbol,PBW.unit_symbol]
    · intro x hx
      simp only [u,map_sum,map_mul]
      exact hs.pair i j x hx
  | add _ _ ih ik =>
    obtain ⟨u,hu,eu,su⟩ := ih
    obtain ⟨v,hv,ev,sv⟩ := ik
    refine ⟨u+v,Submodule.add_mem _ hu hv,by rw [map_add,eu,ev]; rfl,fun x hx ↦ ?_⟩
    rw [map_add,LinearMap.add_apply]
    exact S.add_mem (su x hx) (sv x hx)
  | mul _ _ ih ik =>
    obtain ⟨u,hu,eu,su⟩ := ih
    obtain ⟨v,hv,ev,sv⟩ := ik
    refine ⟨u*v,PBW.mul hu hv,funext fun X ↦ by rw [PBW.mul_symbol hu hv,eu,ev],fun x hx ↦ ?_⟩
    rw [map_mul,Module.End.mul_apply]
    exact su _ (sv x hx)

end Upq.Kernel
