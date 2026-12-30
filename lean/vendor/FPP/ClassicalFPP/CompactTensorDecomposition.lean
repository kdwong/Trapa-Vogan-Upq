import ClassicalFPP.FiniteIsotypicTensorDecomposition
import ClassicalFPP.ProductMultiplicityBounds
import ClassicalFPP.CompactGroupMultiplicity

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped MonoidAlgebra TensorProduct

namespace ClassicalFPP

variable {A B M G H U W : Type*} [Ring A] [Ring B]
  [Algebra ℂ A] [Algebra ℂ B] [Group G] [Group H]
  [AddCommGroup M] [Module ℂ M] [Module A M] [Module B M]
  [IsScalarTower ℂ A M] [IsScalarTower ℂ B M] [SMulCommClass A B M]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The tensor decomposition in Corollary 10.2 follows from one finite joint
compact isotypic intersection and complete reducibility for the first compact
action. Neither tensor factor is assumed finite-dimensional. -/
theorem tensor_decomposition_of_finite_compact_isotypic_intersection
    (κ : G →* A) (κ₂ : H →* B)
    (hsemi : IsSemisimpleRepresentation (algebraActionRepresentation κ M))
    (hX : ∀ T : Submodule ℂ M,
      (∀ a : A, ∀ m ∈ T, a • m ∈ T) →
      (∀ b : B, ∀ m ∈ T, b • m ∈ T) → T = ⊥ ∨ T = ⊤)
    (τ : Representation ℂ G U) [IsIrreducible τ] (σ : Representation ℂ H W)
    (hτ : isotypic τ (algebraActionRepresentation κ M) ≠ ⊥)
    (hσ : isotypic σ (algebraActionRepresentation κ₂ M) ≠ ⊥)
    [FiniteDimensional ℂ ↥(isotypic τ (algebraActionRepresentation κ M) ⊓
      isotypic σ (algebraActionRepresentation κ₂ M))] :
    ∃ N : Submodule A M,
      N.restrictScalars ℂ ≤ isotypic σ (algebraActionRepresentation κ₂ M) ∧
      IsSimpleModule A N ∧ IsSimpleModule B (N →ₗ[A] M) ∧
      ∃ E : N ⊗[ℂ] (N →ₗ[A] M) ≃ₗ[ℂ] M, ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by
  let ρ := algebraActionRepresentation κ M
  let R := ℂ[G]
  let f := MonoidAlgebra.lift ℂ A G κ
  have hρ : ρ.asAlgebraHom = (Algebra.lsmul ℂ ℂ M).comp f := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp only [asAlgebraHom_single_one, AlgHom.comp_apply]
      change ρ g = (Algebra.lsmul ℂ ℂ M)
        ((MonoidAlgebra.lift ℂ A G κ) (MonoidAlgebra.single g 1))
      rw [MonoidAlgebra.lift_single, one_smul]
      rfl
    · ext
  let : Module R M := inferInstanceAs (Module R ρ.asModule)
  let : IsScalarTower ℂ R M := inferInstanceAs (IsScalarTower ℂ R ρ.asModule)
  let : Module R A := Module.compHom A f.toRingHom
  let : IsScalarTower R A M := ⟨fun r a m => by
    change (f r * a) • m = ρ.asAlgebraHom r (a • m)
    rw [hρ]
    exact mul_smul (f r) a m⟩
  let : SMulCommClass R B M := ⟨fun r b m => by
    change ρ.asAlgebraHom r (b • m) = b • ρ.asAlgebraHom r m
    rw [hρ]
    exact smul_comm (f r) b m⟩
  let : IsSemisimpleModule R M :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hsemi
  have hS : (isotypicComponent R M τ.asModule).restrictScalars ℂ = isotypic τ ρ := by
    change (isotypicComponent ℂ[G] ρ.asModule τ.asModule).restrictScalars ℂ = isotypic τ ρ
    rw [← isotypicSubrepresentation_asSubmodule τ ρ]
    rfl
  have hS₀ : isotypicComponent R M τ.asModule ≠ ⊥ := by
    intro h
    apply hτ
    rw [← hS, h]
    rfl
  let S : isotypicComponents R M := ⟨isotypicComponent R M τ.asModule,
    mem_isotypicComponents_iff.mpr ⟨IsIsotypic.isotypicComponent R M τ.asModule,
      Submodule.IsFullyInvariant.isotypicComponent R M τ.asModule, hS₀⟩⟩
  let F : Submodule A M :=
    { (isotypic σ (algebraActionRepresentation κ₂ M)).toAddSubmonoid with
      smul_mem' := fun a m hm => by
        let L : IntertwiningMap (algebraActionRepresentation κ₂ M)
            (algebraActionRepresentation κ₂ M) :=
          ⟨Algebra.lsmul ℂ ℂ M a, fun h => LinearMap.ext fun x => smul_comm a (κ₂ h) x⟩
        exact product_intertwiner_mem_isotypic σ L hm }
  have hF : F ≠ ⊥ := by
    intro h
    apply hσ
    change F.restrictScalars ℂ = ⊥
    rw [h]
    rfl
  let J := isotypic τ ρ ⊓ isotypic σ (algebraActionRepresentation κ₂ M)
  let L : ((S.val.restrictScalars ℂ).comap (F.subtype.restrictScalars ℂ)) →ₗ[ℂ] J :=
    { toFun := fun m => ⟨m.val.val, ⟨by rw [← hS]; exact m.property, m.val.property⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : FiniteDimensional ℂ ((S.val.restrictScalars ℂ).comap (F.subtype.restrictScalars ℂ)) :=
    FiniteDimensional.of_injective L (fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : J => (z.val : M)) h)))
  obtain ⟨N, hNF, hN, hH, E, hE⟩ :=
    tensor_decomposition_of_finite_isotypic_intersection (R := R) hX S F hF
  exact ⟨N, hNF, hN, hH, E, hE⟩

end ClassicalFPP
