import Upq.Aq.ExteriorSpectrum

/-! # The top exterior power of an invariant subspace -/

noncomputable section
open ClassicalFPP ClassicalFPP.LieCochain
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic

theorem volume_of_injection {U W α : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ U] {d : ℕ} (hd : d = Module.finrank ℂ U)
    {f : U →ₗ[ℂ] W} (hf : Function.Injective f) (D : α → Module.End ℂ U) (E : α → Module.End ℂ W)
    (he : ∀ x v, f (D x v) = E x (f v)) (c : α → ℂ) (hc : ∀ x, c x = LinearMap.trace ℂ U (D x)) :
    ∃ a : ⋀[ℂ]^d W, a ≠ 0 ∧ ∀ x, exteriorAction (E x) d a = c x • a := by
  subst d
  let d := Module.finrank ℂ U
  have : Nontrivial (↥(⋀[ℂ]^d U)) :=
    Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (by rw [exteriorPower.finrank_eq,Nat.choose_self])
  obtain ⟨v,hv⟩ := exists_ne (0 : ↥(⋀[ℂ]^d U))
  refine ⟨exteriorPower.map d f v, (map_ne_zero_iff _ (exteriorPower.map_injective_field hf)).mpr hv, fun x ↦ ?_⟩
  rw [hc,← exteriorAction_natural f (D x) (E x) (he x),topExteriorAction_eq_trace,map_smul]

end Upq.Aq.Parabolic
end
