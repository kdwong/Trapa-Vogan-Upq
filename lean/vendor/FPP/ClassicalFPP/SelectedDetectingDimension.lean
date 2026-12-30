import SharedGK.Modules.Basic
import ClassicalFPP.FiniteIsotypicEvaluation
import ClassicalFPP.LanglandsImageMultiplicity
import ClassicalFPP.CompactInductionMaps

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

variable {K F V W Z J : Type*} [Group K]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup J] [Module ℂ J]

/-- The sorted factorization identifies the two ranges as vector
spaces. This identification can use admissibility of the image to
obtain finite dimension. -/
def sortedFactorizationRangeEquiv
    {M M' N L L' : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    [AddCommGroup N] [Module ℂ N] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup L'] [Module ℂ L']
    (A : M →ₗ[ℂ] L) (B : M' →ₗ[ℂ] N) (C : N →ₗ[ℂ] L')
    (R : M ≃ₗ[ℂ] M') (S : L ≃ₗ[ℂ] L')
    (hA : S.toLinearMap.comp A = C.comp (B.comp R.toLinearMap))
    (hC : Set.InjOn C B.range) : B.range ≃ₗ[ℂ] A.range := by
  have he (x : M) : S.symm (C (B (R x))) = A x := by
    rw [← show S (A x) = C (B (R x)) from LinearMap.congr_fun hA x, S.symm_apply_apply]
  let F : B.range →ₗ[ℂ] A.range :=
    (S.symm.toLinearMap.comp (C.comp B.range.subtype)).codRestrict A.range (by
      rintro ⟨_, x, rfl⟩
      exact ⟨R.symm x, by rw [← he, R.apply_symm_apply]; rfl⟩)
  apply LinearEquiv.ofBijective F
  refine ⟨fun a b hab ↦ Subtype.ext (hC a.property b.property ?_), ?_⟩
  · exact S.symm.injective (congrArg Subtype.val hab)
  · rintro ⟨_, x, rfl⟩
    exact ⟨⟨B (R x), ⟨R x, rfl⟩⟩, Subtype.ext (he x)⟩

/-- If the detecting multiplicity of the algebraic image is finite,
its isotypic dimension follows from the sorted factorization. -/
theorem selected_detecting_dimension_of_sorted_factorization_of_imageFinite
    (τ : Representation ℂ K F) [IsIrreducible τ] (η : Representation ℂ K J)
    [FiniteDimensional ℂ (τ.IntertwiningMap η)]
    {M M' N L L' : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    [AddCommGroup N] [Module ℂ N] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup L'] [Module ℂ L']
    (A : M →ₗ[ℂ] L) (B : M' →ₗ[ℂ] N) (C : N →ₗ[ℂ] L')
    (R : M ≃ₗ[ℂ] M') (S : L ≃ₗ[ℂ] L')
    (e : (τ.IntertwiningMap η) ≃ₗ[ℂ] A.range)
    (hA : S.toLinearMap.comp A = C.comp (B.comp R.toLinearMap))
    (hC : Set.InjOn C B.range) :
    FiniteDimensional ℂ (isotypic τ η) ∧
      Module.finrank ℂ (isotypic τ η) = Module.finrank ℂ B.range * Module.finrank ℂ F := by
  let E := isotypicEvaluationEquiv τ η
  refine ⟨Module.Finite.equiv E, ?_⟩
  rw [← E.finrank_eq, Module.finrank_tensorProduct, e.finrank_eq,
    (sortedFactorizationRangeEquiv A B C R S hA hC).finrank_eq]

/-- The dimension of the full detecting isotypic space follows from the image
and factorization identities on the detecting multiplicity spaces. -/
theorem selected_detecting_dimension_of_restricted_factorization
    (τ : Representation ℂ K F) [IsIrreducible τ] (η : Representation ℂ K J)
    {M N L : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup L] [Module ℂ L]
    (A : M →ₗ[ℂ] L) (B : M →ₗ[ℂ] N) (C : N →ₗ[ℂ] L)
    (e : (τ.IntertwiningMap η) ≃ₗ[ℂ] A.range) (hA : A = C.comp B)
    (hC : Set.InjOn C B.range) :
    FiniteDimensional ℂ (isotypic τ η) ∧
      Module.finrank ℂ (isotypic τ η) = Module.finrank ℂ B.range * Module.finrank ℂ F := by
  let : FiniteDimensional ℂ (τ.IntertwiningMap η) := Module.Finite.equiv e.symm
  let E := isotypicEvaluationEquiv τ η
  refine ⟨Module.Finite.equiv E, ?_⟩
  rw [← E.finrank_eq, Module.finrank_tensorProduct, e.finrank_eq, hA,
    finrank_range_comp_of_injOn _ _ hC]

/-- Sorting the source and target on the detecting multiplicity spaces
preserves the rank furnished by the intermediate Levi factor. The actual
image theorem can be applied in the dominant order and the factorization
in any order related to it by the indicated isomorphisms. -/
theorem selected_detecting_dimension_of_sorted_factorization
    (τ : Representation ℂ K F) [IsIrreducible τ] (η : Representation ℂ K J)
    {M M' N L L' : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup M'] [Module ℂ M'] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup L] [Module ℂ L] [AddCommGroup L'] [Module ℂ L']
    (A : M →ₗ[ℂ] L) (B : M' →ₗ[ℂ] N) (C : N →ₗ[ℂ] L')
    (R : M ≃ₗ[ℂ] M') (S : L ≃ₗ[ℂ] L')
    (e : (τ.IntertwiningMap η) ≃ₗ[ℂ] A.range)
    (hA : S.toLinearMap.comp A = C.comp (B.comp R.toLinearMap))
    (hC : Set.InjOn C B.range) :
    FiniteDimensional ℂ (isotypic τ η) ∧
      Module.finrank ℂ (isotypic τ η) = Module.finrank ℂ B.range * Module.finrank ℂ F := by
  letI : FiniteDimensional ℂ (τ.IntertwiningMap η) := Module.Finite.equiv e.symm
  exact selected_detecting_dimension_of_sorted_factorization_of_imageFinite τ η A B C R S e hA hC

/-- The dimension of the full detecting isotypic space is the type dimension
times the rank of the fixed intermediate factor on multiplicities. -/
theorem selected_detecting_dimension_of_factorization
    (τ : Representation ℂ K F) [IsIrreducible τ]
    {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    {ξ : Representation ℂ K Z} {η : Representation ℂ K J}
    [IsSemisimpleRepresentation ρ] [FiniteDimensional ℂ (τ.IntertwiningMap ρ)]
    (A : ρ.IntertwiningMap σ) (B : ρ.IntertwiningMap ξ) (C : ξ.IntertwiningMap σ)
    (e : A.range.toRepresentation.Equiv η) (hA : A = C.comp B)
    (hC : Set.InjOn (IntertwiningMap.llcomp τ ξ σ C) (IntertwiningMap.llcomp τ ρ ξ B).range) :
    FiniteDimensional ℂ (ClassicalFPP.isotypic τ η) ∧
      Module.finrank ℂ (ClassicalFPP.isotypic τ η) =
        Module.finrank ℂ (IntertwiningMap.llcomp τ ρ ξ B).range * Module.finrank ℂ F := by
  exact selected_detecting_dimension_of_restricted_factorization τ η _ _ _
    (selectedImageMultiplicityEquiv τ A e) (by rw [hA, multiplicityMap_comp]) hC
/-- A coefficient intertwiner injective on every full local isotypic space
in the restriction of the detecting type induces an injection on its compact
multiplicity space. -/
theorem compactInduced_multiplicity_injective_of_branching
    {C E H B : Type*} [Group C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace K] [ChartedSpace H K]
    {L : B → Type*} [∀ b, AddCommGroup (L b)] [∀ b, Module ℂ (L b)]
    (i : C →* K) (τ : Representation ℂ K F)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
    (ρ : Representation ℂ C V) (σ : Representation ℂ C W)
    (F₀ : ρ.IntertwiningMap σ) (β : ∀ b, Representation ℂ C (L b))
    (j : ∀ b, (β b).IntertwiningMap (τ.comp i))
    (hspan : (⨆ b, (j b).toLinearMap.range) = ⊤)
    (hF : ∀ b, Set.InjOn F₀ (isotypic (β b) ρ)) :
    Function.Injective (IntertwiningMap.llcomp τ _ _
      (CompactSections.compactInducedMap (I := I) i ρ σ F₀)) := by
  let : AddCommGroup (smoothLocallyFinitePart I (coind i ρ)).toSubmodule :=
    Submodule.addCommGroup (R := ℂ) _
  let : AddCommGroup (smoothLocallyFinitePart I (coind i σ)).toSubmodule :=
    Submodule.addCommGroup (R := ℂ) _
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let e := smoothCompactCoinducedIntertwiningEquiv i τ ρ inferInstance hτ
  have hz (x : F) : F₀ (e f x) = 0 :=
    congrArg (fun T : τ.IntertwiningMap (smoothLocallyFinitePart I (coind i σ)).toRepresentation ↦
      (T x).val.val 1) hf
  have hk : (e f).toLinearMap.ker = ⊤ := by
    refine top_unique (hspan.symm.le.trans (iSup_le fun b x hx ↦ ?_))
    obtain ⟨u, rfl⟩ := hx
    have hmem : e f (j b u) ∈ isotypic (β b) ρ :=
      ⟨(e f).comp (j b) ⊗ₜ[ℂ] u, rfl⟩
    exact hF b hmem ((isotypic (β b) ρ).zero_mem) ((hz _).trans (map_zero F₀).symm)
  apply e.injective
  rw [map_zero]
  exact IntertwiningMap.ext (LinearMap.ker_eq_top.mp hk)
end ClassicalFPP
