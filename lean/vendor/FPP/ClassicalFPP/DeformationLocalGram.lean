import ClassicalFPP.Inertia
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section

open Filter
open scoped Topology

namespace ClassicalFPP

private theorem eventually_radical_bot_and_inertia {T V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : T → QuadraticForm ℝ V) (hc : Continuous fun p : T × V ↦ A p.1 p.2)
    (t : T) (ht : (A t).radical = ⊥) :
    ∀ᶠ u in 𝓝 t, (A u).radical = ⊥ ∧ sigPos (A u) = sigPos (A t) ∧
      sigNeg (A u) = sigNeg (A t) := by
  obtain ⟨P, hP, hp⟩ := exists_finrank_eq_sigPos_and_posDef (A t)
  obtain ⟨N, hN, hn⟩ := exists_finrank_eq_sigNeg_and_negDef (A t)
  have hc' : Continuous fun p : T × V ↦ (-A p.1) p.2 := hc.neg
  have hs := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A t)
  rw [ht, finrank_bot, add_zero] at hs
  filter_upwards [eventually_posDef_restrict A hc P hp,
    eventually_posDef_restrict (fun u ↦ -A u) hc' N hn] with u hPu hNu
  have hp' := hP ▸ le_sigPos_of_posDef (Q := A u) hPu
  have hn' := hN ▸ le_sigNeg_of_negDef (Q := A u) hNu
  have hu := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A u)
  exact ⟨Submodule.finrank_eq_zero.mp (by omega), by omega, by omega⟩

/-- The Gram-basis step of Theorem 3.12. On a connected parameter space of fixed
dimension, continuous pullbacks along sections that form a basis at the chosen
parameter imply constant inertia for the varying nondegenerate forms. -/
theorem deformation_inertia_eq_of_local_gram {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] {E : T → Type*} [∀ t, AddCommGroup (E t)]
    [∀ t, Module ℝ (E t)] [∀ t, FiniteDimensional ℝ (E t)]
    (Q : ∀ t, QuadraticForm ℝ (E t)) (m : ℕ)
    (hdim : ∀ t, Module.finrank ℝ (E t) = m) (hnd : ∀ t, (Q t).radical = ⊥)
    (hgram : ∀ t, ∃ f : ∀ u, (Fin m → ℝ) →ₗ[ℝ] E u,
      Function.Bijective (f t) ∧ Continuous (fun p : T × (Fin m → ℝ) ↦ Q p.1 (f p.1 p.2)))
    (s t : T) : sigPos (Q s) = sigPos (Q t) ∧ sigNeg (Q s) = sigNeg (Q t) := by
  let g := fun u ↦ (sigPos (Q u), sigNeg (Q u))
  have hg : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 fun u ↦ by
    obtain ⟨f, hfu, hc⟩ := hgram u
    let A := fun v ↦ (Q v).comp (f v)
    have he (v : T) (hf : Function.Bijective (f v)) : (A v).Equivalent (Q v) :=
      ⟨{ toLinearEquiv := LinearEquiv.ofBijective (f v) hf, map_app' := fun _ ↦ rfl }⟩
    have hAu : (A u).radical = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      rw [(he u hfu).rank_radical_eq, hnd u, finrank_bot]
    filter_upwards [eventually_radical_bot_and_inertia A hc u hAu] with v hv
    have hfv : Function.Injective (f v) := LinearMap.ker_eq_bot.mp (le_bot_iff.mp fun x hx ↦ by
      rw [← hv.1]
      apply QuadraticMap.mem_radical_iff'.mpr
      have hx' : f v x = 0 := hx
      exact ⟨by simp [A, hx'], fun y ↦ by simp [A, map_add, hx']⟩)
    have hfvs : Function.Surjective (f v) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim v])).mp hfv
    exact Prod.ext (((he v ⟨hfv, hfvs⟩).sigPos_eq.symm.trans hv.2.1).trans (he u hfu).sigPos_eq)
      (((he v ⟨hfv, hfvs⟩).sigNeg_eq.symm.trans hv.2.2).trans (he u hfu).sigNeg_eq)
  have h := hg.apply_eq_of_preconnectedSpace s t
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end ClassicalFPP
