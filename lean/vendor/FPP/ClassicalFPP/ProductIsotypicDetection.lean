import ClassicalFPP.SemisimpleIsotypicProjection
import ClassicalFPP.CommutingFactorDetection

noncomputable section

namespace ClassicalFPP

variable {R A B M : Type*} [Ring R] [Ring A] [Ring B]
  [Algebra ℂ R] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup M] [Module ℂ M] [Module R M] [Module A M] [Module B M]
  [IsScalarTower ℂ R M] [IsScalarTower ℂ A M] [IsScalarTower ℂ B M]
  [Module R A] [IsScalarTower R A M]
  [SMulCommClass A B M] [SMulCommClass R B M] [IsSemisimpleModule R M]

/-- A full isotypic projection commutes with the second factor and preserves
every first-factor submodule. -/
theorem exists_commuting_isotypic_projection (S : isotypicComponents R M) :
    ∃ q : M →ₗ[B] M, q ≠ 0 ∧ (∀ x, q x ∈ S.val) ∧
      ∀ N : Submodule A M, ∀ x ∈ N, q x ∈ N := by
  obtain ⟨p, hr, _, hc, hN⟩ := exists_semisimple_isotypic_projection S
  let f (b : B) : Module.End R M :=
    { toFun := fun x => b • x
      map_add' := smul_add b
      map_smul' := fun r x => (smul_comm r b x).symm }
  let q : M →ₗ[B] M :=
    { toFun := p
      map_add' := p.map_add
      map_smul' := fun b x => LinearMap.congr_fun (hc (f b)) x }
  have hq : q ≠ 0 := by
    intro hz
    have hp : p = 0 := LinearMap.ext fun x =>
      congrArg (fun k : M →ₗ[B] M => k x) hz
    apply (bot_lt_isotypicComponents S.property).ne'
    rw [← hr, hp, LinearMap.range_zero]
  refine ⟨q, hq, ?_, fun N x hx => hN (N.restrictScalars R) x hx⟩
  intro x
  change p x ∈ S.val
  rw [← hr]
  exact ⟨x, rfl⟩

/-- A finite joint compact isotypic intersection produces a simple first-factor
submodule. The ambient module and the factor submodule may be infinite-dimensional. -/
theorem exists_simple_factor_of_finite_isotypic_intersection
    (hX : ∀ T : Submodule ℂ M,
      (∀ a : A, ∀ x ∈ T, a • x ∈ T) →
      (∀ b : B, ∀ x ∈ T, b • x ∈ T) → T = ⊥ ∨ T = ⊤)
    (S : isotypicComponents R M) (F : Submodule A M) (hF : F ≠ ⊥)
    [FiniteDimensional ℂ ((S.val.restrictScalars ℂ).comap (F.subtype.restrictScalars ℂ))] :
    ∃ T : Submodule A F, IsSimpleModule A T := by
  obtain ⟨q, hq, hS, hA⟩ := exists_commuting_isotypic_projection (A := A) (B := B) S
  let E := (S.val.restrictScalars ℂ).comap (F.subtype.restrictScalars ℂ)
  apply exists_simple_factor_of_commuting_detection hX q hq hA F hF E
  exact fun x => hS x.val

/-- Every nonzero first-factor submodule meets each full compact isotypic component. -/
theorem isotypic_intersection_ne_bot_of_joint_irreducible
    (hX : ∀ T : Submodule ℂ M,
      (∀ a : A, ∀ x ∈ T, a • x ∈ T) →
      (∀ b : B, ∀ x ∈ T, b • x ∈ T) → T = ⊥ ∨ T = ⊤)
    (S : isotypicComponents R M) (N : Submodule A M) (hN : N ≠ ⊥) :
    (S.val.restrictScalars ℂ).comap (N.subtype.restrictScalars ℂ) ≠ ⊥ := by
  obtain ⟨q, hq, hS, hA⟩ := exists_commuting_isotypic_projection (A := A) (B := B) S
  obtain ⟨x, hx, hqx⟩ := exists_nonzero_image_of_commuting_actions hX q hq N hN
  intro hz
  have hm : (⟨q x, hA N x hx⟩ : N) ∈
      (S.val.restrictScalars ℂ).comap (N.subtype.restrictScalars ℂ) := hS x
  have he : (⟨q x, hA N x hx⟩ : N) = 0 := by
    simpa only [hz, Submodule.mem_bot] using hm
  exact hqx (congrArg Subtype.val he)

end ClassicalFPP
