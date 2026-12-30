import Upq.Interpolation
import Upq.Covariance

/-! # Attaining an arbitrary highest vector by an invariant operator -/

noncomputable section
namespace Upq.Datum
open Upq.Compact TensorPair Upq.Kernel

variable (D : Datum)

def annihilator (S : Submodule ℂ D.ArraySpace) : Submodule ℂ (Kernel.Array D.p D.q) where
  carrier := {B | ∀ x ∈ S, evaluate D.envelopingAction B x = 0}
  zero_mem' := by intro x _; rw [evaluate_zero, LinearMap.zero_apply]
  add_mem' := by
    intro B C hB hC x hx
    rw [evaluate_add, LinearMap.add_apply, hB x hx, hC x hx, add_zero]
  smul_mem' := by
    intro c B hB x hx
    rw [evaluate_smul, LinearMap.smul_apply, hB x hx, smul_zero]

theorem annihilator_stable {S : Submodule ℂ D.ArraySpace}
    (hs : Stable (coupled D.unitAction) S) :
    Stable (coupled (coupled ad)) (D.annihilator S) := by
  intro a b hab B hB x hx
  rw [evaluate_action, units_action, hB x hx, map_zero, hB _ (hs a b hab x hx), sub_zero]

theorem invariant_density {δ : D.Weight} {v w : D.ArraySpace}
    (hv : v ∈ D.tensorHighest δ) (hne : v ≠ 0) (hw : w ∈ D.tensorHighest δ) :
    ∃ B : Kernel.Array D.p D.q, Invariant B ∧ evaluate D.envelopingAction B v = w := by
  obtain ⟨T,ht,he⟩ := External.highestHom D.rational.defining_rep.dual_rep hv hne hw
  obtain ⟨U,hu,hs,hf⟩ := finite_family D.rational
    (fun kl : Index D.p D.q × Index D.p D.q ↦ v kl.1 kl.2)
  let S := copies (Index D.p D.q) (copies (Index D.p D.q) U)
  have hvS : v ∈ S := fun i j ↦ hu (i,j)
  have hsS : Stable (coupled D.unitAction) S := hs.defining_copies.dual_copies
  obtain ⟨B,hB⟩ := D.interpolate U T
  have hN : ∀ a b, sign a = sign b → coupled (coupled ad) a b B ∈ D.annihilator S := by
    intro a b hab x hx
    rw [evaluate_action, units_action, hB x hx, hB _ (hsS a b hab x hx)]
    exact sub_eq_zero.mpr (ht ⟨(a,b),hab⟩ x).symm
  have hr := (Kernel.adjointRational D.p D.q).defining_rep.dual_rep.defining_rep.dual_rep
  obtain ⟨C,hC,hBC⟩ := Upq.Compact.reynolds hr _ (D.annihilator_stable hsS) B hN
  refine ⟨C,hC,?_⟩
  have h := hBC v hvS
  rw [evaluate_sub, LinearMap.sub_apply, hB v hvS, he, sub_eq_zero] at h
  exact h.symm

end Upq.Datum
