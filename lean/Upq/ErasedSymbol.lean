import Upq.EraseBlock

/-! # The upper block may be moved to the right in the leading symbol -/

noncomputable section
open Finset
namespace Upq.Kernel
variable {p n m r : ℕ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : UEA p n →ₐ[ℂ] Module.End ℂ V) {x : V}

theorem Homogeneous.discard {f : Mat p n → ℂ} (hf : Homogeneous r f)
    (hx : FixedUpper (units ρ) x) :
    ∃ w ∈ PBW.level r, (∀ X, PBW.symbol r w X = f X - f (eraseUpper X)) ∧ ρ w x = 0 := by
  induction hf with
  | constant c => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | zero d => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | entry i j =>
    cases i with
    | inl i =>
      cases j with
      | inl j => exact ⟨_,PBW.unit (.inl j) (.inl i),by simp [PBW.unit_symbol,eraseUpper],hx j i⟩
      | inr j => exact ⟨0,Submodule.zero_mem _,by simp [eraseUpper]⟩
    | inr i => cases j <;> exact ⟨0,Submodule.zero_mem _,by simp [eraseUpper]⟩
  | add _ _ ih ik =>
    obtain ⟨u,hu,eu,zu⟩ := ih
    obtain ⟨v,hv,ev,zv⟩ := ik
    refine ⟨u+v,Submodule.add_mem _ hu hv,fun X ↦ ?_,by simp [zu,zv]⟩
    rw [map_add,Pi.add_apply,eu,ev]
    ring
  | @mul d e f g h k ih ik =>
    obtain ⟨u,hu,eu⟩ := h.erase.lift
    obtain ⟨v,hv,ev⟩ := k.lift
    obtain ⟨w,hw,ew,zw⟩ := ih
    obtain ⟨z,hz,ez,zz⟩ := ik
    have h₁ : v*w ∈ PBW.level (d+e) := by rw [Nat.add_comm d e]; exact PBW.mul hv hw
    refine ⟨u*z+v*w,Submodule.add_mem _ (PBW.mul hu hz) h₁,fun X ↦ ?_,by
      simp [Module.End.mul_apply,zw,zz]⟩
    rw [map_add,Pi.add_apply,PBW.mul_symbol hu hz,eu,ez,Nat.add_comm d e,
      PBW.mul_symbol hv hw,ev,ew]
    ring

end Upq.Kernel
