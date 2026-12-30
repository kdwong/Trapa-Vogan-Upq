import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation

/-! # The finite vectors of a representation -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {K V W : Type*} [Monoid K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A vector is compact-finite if it belongs to a finite-dimensional invariant
subspace. These vectors form a subrepresentation.

Blueprint: harish_chandra.finite_vectors
-/
def kFiniteVectors (ρ : Representation ℂ K V) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v | ∃ S : Subrepresentation ρ, v ∈ S ∧ Module.Finite ℂ S.toSubmodule}
      zero_mem' := ⟨⊥, (⊥ : Submodule ℂ V).zero_mem, by
        change Module.Finite ℂ (⊥ : Submodule ℂ V)
        infer_instance⟩
      add_mem' := fun ⟨S, hx, hS⟩ ⟨T, hy, hT⟩ ↦ by
        let := hS
        let := hT
        refine ⟨S ⊔ T, Submodule.mem_sup.mpr ⟨_, hx, _, hy, rfl⟩, ?_⟩
        change Module.Finite ℂ ↑(S.toSubmodule ⊔ T.toSubmodule)
        infer_instance
      smul_mem' := fun c _ ⟨S, hx, hS⟩ ↦ ⟨S, S.toSubmodule.smul_mem c hx, hS⟩ }
  apply_mem_toSubmodule k _ := fun ⟨S, hx, hS⟩ ↦ ⟨S, S.apply_mem_toSubmodule k hx, hS⟩

/-- It suffices to contain the orbit in a finite-dimensional space.
The containing space need not be invariant.

Blueprint: harish_chandra.finite_vectors
-/
theorem mem_kFiniteVectors_iff (ρ : Representation ℂ K V) (v : V) :
    v ∈ kFiniteVectors ρ ↔
    ∃ S : Submodule ℂ V, Module.Finite ℂ S ∧ ∀ k, ρ k v ∈ S := by
  constructor
  · rintro ⟨T,hv,hT⟩
    exact ⟨T.toSubmodule,hT,fun k ↦ T.apply_mem_toSubmodule k hv⟩
  rintro ⟨S,hS,hs⟩
  let M := Submodule.span ℂ (Set.range fun k ↦ ρ k v)
  have mem (k : K) : ρ k v ∈ M := Submodule.subset_span ⟨k, rfl⟩
  have le : M ≤ S := Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hs k)
  have stable (k : K) : M ≤ M.comap (ρ k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact (show ρ k (ρ l v) ∈ M by simpa only [map_mul, Module.End.mul_apply] using mem (k*l))
  refine ⟨⟨M, fun k _ hx ↦ stable k hx⟩, ?_, Module.Finite.of_injective
    (Submodule.inclusion le) (Submodule.inclusion_injective le)⟩
  change v ∈ M
  simpa using mem 1

/-- A finite vector remains finite on restriction.

Blueprint: harish_chandra.finite_vectors
-/
theorem mem_kFiniteVectors_comp {H : Type*} [Monoid H] {ρ : Representation ℂ K V}
    (i : H →* K) {v : V} (hv : v ∈ kFiniteVectors ρ) :
    v ∈ kFiniteVectors (ρ.comp i) := by
  obtain ⟨T,hv,hT⟩ := hv
  exact ⟨⟨T.toSubmodule,fun h ↦ T.apply_mem_toSubmodule (i h)⟩,hv,hT⟩

/-- The image of a compact-finite vector under an intertwiner is compact-finite.

Blueprint: harish_chandra.finite_vectors
-/
theorem map_mem_kFiniteVectors {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (f : Representation.IntertwiningMap ρ τ) {v : V} (hv : v ∈ kFiniteVectors ρ) :
    f v ∈ kFiniteVectors τ := by
  obtain ⟨S, hvS, hS⟩ := hv
  let fS : Representation.IntertwiningMap S.toRepresentation τ :=
    ⟨f.toLinearMap.comp S.toSubmodule.subtype, fun k ↦ by
      ext w
      exact f.isIntertwining ρ τ k w.val⟩
  exact ⟨fS.range, ⟨⟨v, hvS⟩, rfl⟩, Module.Finite.range fS.toLinearMap⟩

end Langlands.RealCoveringGroups
