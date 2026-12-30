import ClassicalFPP.AdjointTrace
import ClassicalFPP.ConjugateComodule

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Finite-dimensional right separation supplies the adjoint of every linear map;
the coefficient form may be indefinite or degenerate. -/
theorem exists_finiteHermitianAdjoint (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : H.SeparatingRight) (K : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (F : V →ₗ[ℂ] W) :
    ∃ A : W →ₗ[ℂ] V, ∀ v w, H v (A w) = K (F v) w := by
  let c := ConjugateSpace.of V
  letI : FiniteDimensional ℂ (ConjugateSpace V) :=
    Module.Finite.of_surjective c.toLinearMap c.surjective
  have hstar : Function.Bijective (starRingEnd ℂ) := by
    constructor
    · intro a b h
      simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) h
    · intro a
      exact ⟨conj a, starRingEnd_self_apply a⟩
  have hdim : Module.finrank ℂ V = Module.finrank ℂ (ConjugateSpace V) :=
    congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) c.toAddEquiv hstar
      (fun a v ↦ c.map_smul' a v))
  let J : V →ₗ[ℂ] Module.Dual ℂ (ConjugateSpace V) := H.flip.compl₂ c.symm.toLinearMap
  have hinj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply hH v
    intro x
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (c x)
    change H (c.symm (c x)) v = 0 at h
    simpa only [c.symm_apply_apply] using h
  let e := J.linearEquivOfInjective hinj
    (hdim.trans (Subspace.dual_finrank_eq (K := ℂ) (V := ConjugateSpace V)).symm)
  let L : W →ₗ[ℂ] Module.Dual ℂ (ConjugateSpace V) :=
    K.flip.compl₂ (F.comp c.symm.toLinearMap)
  refine ⟨e.symm.toLinearMap.comp L, ?_⟩
  intro v w
  change H v (e.symm (L w)) = K (F v) w
  have h := LinearMap.congr_fun (e.apply_symm_apply (L w)) (c v)
  change H (c.symm (c v)) (e.symm (L w)) = K (F (c.symm (c v))) w at h
  simpa only [c.symm_apply_apply] using h

end ClassicalFPP

