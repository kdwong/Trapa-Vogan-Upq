import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Connected.Clopen

noncomputable section

open Filter
open scoped Topology

namespace ClassicalFPP

variable {T E : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive definiteness on a fixed subspace persists near a parameter. -/
theorem eventually_posDef_restrict (Q : T → QuadraticForm ℝ E)
    (hc : Continuous fun p : T × E ↦ Q p.1 p.2)
    (S : Submodule ℝ E) {t : T} (ht : ((Q t).restrict S).PosDef) :
    ∀ᶠ u in 𝓝 t, ((Q u).restrict S).PosDef := by
  let : ProperSpace S := FiniteDimensional.proper ℝ S
  have hunit : ∀ᶠ u in 𝓝 t, ∀ v ∈ Metric.sphere (0 : S) 1, 0 < Q u v := by
    apply (isCompact_sphere (0 : S) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hce : Continuous fun p : T × S ↦ Q p.1 p.2.val :=
      hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact continuousAt_const.eventually_lt hce.continuousAt (ht v hv0)
  filter_upwards [hunit] with u hu v hv
  let w := NormedSpace.normalize v
  have hw : w ∈ Metric.sphere (0 : S) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize hv
  have hs : ‖v‖ • w.val = v.val := congrArg Subtype.val (NormedSpace.norm_smul_normalize v)
  change 0 < Q u v.val
  rw [← hs, QuadraticMap.map_smul, smul_eq_mul]
  exact mul_pos (mul_self_pos.mpr (norm_ne_zero_iff.mpr hv)) (hu w hw)

/-- The two inertia indices are locally constant when the radical dimension is constant. -/
theorem inertia_locallyConstant (Q : T → QuadraticForm ℝ E)
    (hc : Continuous fun p : T × E ↦ Q p.1 p.2)
    (r : ℕ) (hr : ∀ t, Module.finrank ℝ (Q t).radical = r) (t : T) :
    ∀ᶠ u in 𝓝 t, sigPos (Q u) = sigPos (Q t) ∧ sigNeg (Q u) = sigNeg (Q t) := by
  obtain ⟨P, hP, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q t)
  obtain ⟨N, hN, hn⟩ := exists_finrank_eq_sigNeg_and_negDef (Q t)
  have hneg : Continuous fun p : T × E ↦ (-Q p.1) p.2 := by
    change Continuous fun p : T × E ↦ -(Q p.1 p.2)
    exact hc.neg
  filter_upwards [eventually_posDef_restrict Q hc P hp,
    eventually_posDef_restrict (fun u ↦ -Q u) hneg N hn] with u huP huN
  have hp' := le_sigPos_of_posDef (Q := Q u) huP
  have hn' := le_sigNeg_of_negDef (Q := Q u) huN
  rw [hP] at hp'
  rw [hN] at hn'
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q t)
  have hu := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q u)
  rw [hr t] at ht
  rw [hr u] at hu
  omega

/-- A continuous family of constant rank has constant inertia on a connected parameter space. -/
theorem inertia_eq_of_preconnected [PreconnectedSpace T]
    (Q : T → QuadraticForm ℝ E)
    (hc : Continuous fun p : T × E ↦ Q p.1 p.2)
    (r : ℕ) (hr : ∀ t, Module.finrank ℝ (Q t).radical = r) (s t : T) :
    sigPos (Q s) = sigPos (Q t) ∧ sigNeg (Q s) = sigNeg (Q t) := by
  let f := fun u ↦ (sigPos (Q u), sigNeg (Q u))
  have hf : ∀ u, ∀ᶠ v in 𝓝 u, f v = f u := by
    intro u
    filter_upwards [inertia_locallyConstant Q hc r hr u] with v hv
    exact Prod.ext hv.1 hv.2
  have hcl : IsClopen {u | f u = f t} := by
    constructor
    · rw [← isOpen_compl_iff]
      exact isOpen_iff_mem_nhds.mpr fun u hu ↦ (hf u).mono fun v hv ↦ by simpa [hv] using hu
    · exact isOpen_iff_mem_nhds.mpr fun u hu ↦ (hf u).mono fun v hv ↦ hv.trans hu
  have he := hcl.eq_univ ⟨t, rfl⟩
  have hs : s ∈ {u | f u = f t} := he.symm ▸ Set.mem_univ s
  exact ⟨congrArg Prod.fst hs, congrArg Prod.snd hs⟩

end ClassicalFPP
