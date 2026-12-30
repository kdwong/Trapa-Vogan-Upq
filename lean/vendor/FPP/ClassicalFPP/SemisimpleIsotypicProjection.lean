import SharedGK.Modules.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic

noncomputable section

namespace ClassicalFPP

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [IsSemisimpleModule R M]

/-- The full isotypic projection commutes with every module endomorphism and
preserves every submodule. This gives the compact projections used in Corollary 10.2. -/
theorem exists_semisimple_isotypic_projection (S : isotypicComponents R M) :
    ∃ p : Module.End R M, p.range = S.val ∧
      (∀ x ∈ S.val, p x = x) ∧
      (∀ f : Module.End R M, p * f = f * p) ∧
      ∀ N : Submodule R M, ∀ x ∈ N, p x ∈ N := by
  classical
  let e := IsSemisimpleModule.endRingEquiv R M
  let q : ∀ c : isotypicComponents R M, Module.End R c.val := Pi.single S 1
  let p := e.symm q
  have he : e p = q := e.apply_symm_apply _
  have hp (j : isotypicComponents R M) (x : j.val) :
      p (x : M) = if j = S then (x : M) else 0 := by
    have h := congrArg (fun f : ∀ c : isotypicComponents R M, Module.End R c.val => f j x) he
    have h' := congrArg (fun z : j.val => (z : M)) h
    change p (x : M) = ((q j x : j.val) : M) at h'
    by_cases hj : j = S
    · subst j
      simpa [q] using h'
    · simpa [q, hj] using h'
  have hleft (x : M) (hx : x ∈ S.val) : p x = x := by
    simpa using hp S ⟨x, hx⟩
  have hrange (x : M) : p x ∈ S.val := by
    have ht : (⨆ j : isotypicComponents R M, j.val) = ⊤ :=
      (sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents R M)
    apply Submodule.iSup_induction (fun j : isotypicComponents R M => j.val)
      (motive := fun x => p x ∈ S.val) (ht ▸ Submodule.mem_top (x := x))
    · intro j y hy
      rw [hp j ⟨y, hy⟩]
      split_ifs with hj
      · simpa only [hj] using hy
      · exact S.val.zero_mem
    · simpa only [map_zero] using S.val.zero_mem
    · intro y z hy hz
      simpa only [map_add] using S.val.add_mem hy hz
  have hcomm (f : Module.End R M) : p * f = f * p := by
    apply e.injective
    rw [map_mul, map_mul, he]
    apply funext
    intro j
    by_cases hj : j = S
    · subst j
      simp [q]
    · simp [q, Pi.single_eq_of_ne hj]
  refine ⟨p, ?_, hleft, hcomm, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact hrange x
    · intro x hx
      exact ⟨x, hleft x hx⟩
  · intro N x hx
    let P : Module.End (Module.End R M) M :=
      { toFun := p
        map_add' := p.map_add
        map_smul' := fun f y => LinearMap.congr_fun (hcomm f) y }
    obtain ⟨a, ha⟩ := jacobson_density P {x}
    have hpx : p x = a • x := ha x (Finset.mem_singleton_self x)
    rw [hpx]
    exact N.smul_mem a hx

end ClassicalFPP
