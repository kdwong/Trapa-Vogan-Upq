import ClassicalFPP.ProductIsotypicDetection
import ClassicalFPP.FiniteIsotypicSchur
import ClassicalFPP.CommutingTensorDecomposition

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {R A B M : Type*} [Ring R] [Ring A] [Ring B]
  [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup M] [Module ℂ M] [Module R M] [Module A M] [Module B M]
  [IsScalarTower ℂ R M] [IsScalarTower ℂ A M] [IsScalarTower ℂ B M]
  [Module R A] [IsScalarTower R A M]
  [SMulCommClass A B M] [SMulCommClass R B M] [IsSemisimpleModule R M]

/-- The algebraic external tensor decomposition used in Corollary 10.2.
A finite joint compact isotypic intersection suffices; neither the ambient
module nor either irreducible factor is assumed finite-dimensional. -/
theorem tensor_decomposition_of_finite_isotypic_intersection
    (hX : ∀ T : Submodule ℂ M,
      (∀ a : A, ∀ x ∈ T, a • x ∈ T) →
      (∀ b : B, ∀ x ∈ T, b • x ∈ T) → T = ⊥ ∨ T = ⊤)
    (S : isotypicComponents R M) (F : Submodule A M) (hF : F ≠ ⊥)
    [FiniteDimensional ℂ ((S.val.restrictScalars ℂ).comap (F.subtype.restrictScalars ℂ))] :
    ∃ N : Submodule A M, N ≤ F ∧ IsSimpleModule A N ∧
      IsSimpleModule B (N →ₗ[A] M) ∧
      ∃ E : N ⊗[ℂ] (N →ₗ[A] M) ≃ₗ[ℂ] M, ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by
  obtain ⟨T, hT⟩ := exists_simple_factor_of_finite_isotypic_intersection hX S F hF
  let N := T.map F.subtype
  let e : T ≃ₗ[A] N := T.equivMapOfInjective F.subtype F.subtype_injective
  let : IsSimpleModule A T := hT
  let : IsSimpleModule A N := IsSimpleModule.congr e.symm
  have hNF : N ≤ F := F.map_subtype_le T
  let E₀ := (S.val.restrictScalars ℂ).comap (F.subtype.restrictScalars ℂ)
  let E₁ := (S.val.restrictScalars ℂ).comap (N.subtype.restrictScalars ℂ)
  let j : E₁ →ₗ[ℂ] E₀ :=
    { toFun := fun x => ⟨⟨x.val.val, hNF x.val.property⟩, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : FiniteDimensional ℂ E₁ := FiniteDimensional.of_injective j (by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : E₀ => (z.val.val : M)) h)))
  have hN : N ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial A N)
  have hEnd := endomorphism_scalar_of_finite_isotypic_intersection S N
    (isotypic_intersection_ne_bot_of_joint_irreducible hX S N hN)
  have hi : N.subtype ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hx₀⟩ := N.ne_bot_iff.mp hN
    exact hx₀ (LinearMap.congr_fun hz ⟨x, hx⟩)
  exact ⟨N, hNF, inferInstance, commuting_tensor_decomposition hEnd hX N.subtype hi⟩

end ClassicalFPP
