import ClassicalFPP.IsotypicActionQuotient
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

noncomputable section

open Representation
open scoped MonoidAlgebra TensorProduct

namespace ClassicalFPP

variable {G H U W M : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup M] [Module ℂ M]

private theorem product_groupAlgebra_commute (ρ : Representation ℂ (G × H) M)
    (r : ℂ[G]) (s : ℂ[H]) (x : M) :
    (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r
        ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x) =
      (Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s
        ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r x) := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    induction s using MonoidAlgebra.induction_on with
    | of h =>
      simp only [Representation.asAlgebraHom_of]
      change ρ (g, 1) (ρ (1, h) x) = ρ (1, h) (ρ (g, 1) x)
      have hc : (g, 1) * (1, h) = (1, h) * (g, 1) := by ext <;> simp
      exact congrArg (fun f : Module.End ℂ M => f x)
        ((map_mul ρ (g, 1) (1, h)).symm.trans
          ((congrArg ρ hc).trans (map_mul ρ (1, h) (g, 1))))
    | add s t hs ht =>
      simpa only [map_add, LinearMap.add_apply, Representation.asAlgebraHom_of,
        MonoidHom.comp_apply] using congrArg₂ (· + ·) hs ht
    | smul c s hs =>
      simpa only [map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_of,
        MonoidHom.comp_apply] using congrArg (fun y => c • y) hs
  | add r t hr ht => simp [map_add, hr, ht]
  | smul c r hr => simp [map_smul, hr]

private def productActionBilinear (ρ : Representation ℂ (G × H) M) (x : M) :
    ℂ[G] →ₗ[ℂ] ℂ[H] →ₗ[ℂ] M :=
  LinearMap.mk₂ ℂ (fun r s =>
    (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r
      ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x))
    (by intros; simp [map_add]) (by intros; simp [map_smul])
    (by intros; simp [map_add]) (by intros; simp [map_smul])

private theorem productActionBilinear_equivariant (ρ : Representation ℂ (G × H) M)
    (x : M) (g : G × H) (r : ℂ[G]) (s : ℂ[H]) :
    productActionBilinear ρ x (MonoidAlgebra.of ℂ G g.1 * r)
        (MonoidAlgebra.of ℂ H g.2 * s) = ρ g (productActionBilinear ρ x r s) := by
  change (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) (MonoidAlgebra.of ℂ G g.1 * r)
    ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) (MonoidAlgebra.of ℂ H g.2 * s) x) = _
  simp only [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_of]
  have hc := product_groupAlgebra_commute ρ r (MonoidAlgebra.of ℂ H g.2)
    ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x)
  rw [Representation.asAlgebraHom_of] at hc
  rw [hc]
  change (ρ (g.1, 1) * ρ (1, g.2)) (productActionBilinear ρ x r s) = _
  rw [← map_mul]
  simp

/-- The finite-dimensional test representation associated with two compact types. -/
def jointActionQuotient (τ : Representation ℂ G U) (σ : Representation ℂ H W) :=
  Representation.tprod ((actionQuotientRepresentation τ).comp (MonoidHom.fst G H))
    ((actionQuotientRepresentation σ).comp (MonoidHom.snd G H))

private def quotientOrbitIntertwiner (τ : Representation ℂ G U) (σ : Representation ℂ H W)
    (ρ : Representation ℂ (G × H) M) (x : M)
    (hτ : ∀ r ∈ actionKernel τ, (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r x = 0)
    (hσ : ∀ s ∈ actionKernel σ, (Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x = 0) :
    IntertwiningMap (jointActionQuotient τ σ) ρ := by
  let B := productActionBilinear ρ x
  have h₁ : actionKernel τ ≤ B.ker := by
    intro r hr
    apply LinearMap.ext
    intro s
    change (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r
      ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x) = 0
    rw [product_groupAlgebra_commute, hτ r hr, map_zero]
  have h₂ : actionKernel σ ≤ B.flip.ker := by
    intro s hs
    apply LinearMap.ext
    intro r
    change (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r
      ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x) = 0
    rw [hσ s hs, map_zero]
  let F := TensorProduct.lift (B.liftQ₂ (actionKernel τ) (actionKernel σ) h₁ h₂)
  refine ⟨F, fun g => ?_⟩
  apply TensorProduct.ext'
  intro r s
  refine Submodule.Quotient.induction_on (actionKernel τ) r (fun r => ?_)
  refine Submodule.Quotient.induction_on (actionKernel σ) s (fun s => ?_)
  change productActionBilinear ρ x (MonoidAlgebra.of ℂ G g.1 * r)
    (MonoidAlgebra.of ℂ H g.2 * s) = ρ g (productActionBilinear ρ x r s)
  exact productActionBilinear_equivariant ρ x g r s

private theorem quotientOrbitIntertwiner_one
    (τ : Representation ℂ G U) (σ : Representation ℂ H W)
    (ρ : Representation ℂ (G × H) M) (x : M) (hτ) (hσ) :
    quotientOrbitIntertwiner τ σ ρ x hτ hσ
      ((actionKernel τ).mkQ 1 ⊗ₜ[ℂ] (actionKernel σ).mkQ 1) = x := by
  change (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) 1
    ((Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) 1 x) = x
  simp

/-- Admissibility on one finite-dimensional quotient test bounds the joint
isotypic intersection. This is the compact finiteness used in Corollary 10.2. -/
theorem finite_jointIsotypic_of_quotientMultiplicity
    (τ : Representation ℂ G U) (σ : Representation ℂ H W)
    (ρ : Representation ℂ (G × H) M)
    [FiniteDimensional ℂ (IntertwiningMap (jointActionQuotient τ σ) ρ)] :
    FiniteDimensional ℂ
      ↥(isotypic τ (ρ.comp (MonoidHom.inl G H)) ⊓
        isotypic σ (ρ.comp (MonoidHom.inr G H))) := by
  let F : IntertwiningMap (jointActionQuotient τ σ) ρ →ₗ[ℂ] M :=
    { toFun := fun f => f ((actionKernel τ).mkQ 1 ⊗ₜ[ℂ] (actionKernel σ).mkQ 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : isotypic τ (ρ.comp (MonoidHom.inl G H)) ⊓
      isotypic σ (ρ.comp (MonoidHom.inr G H)) ≤ F.range := by
    intro x hx
    have hτ (r : ℂ[G]) (hr : r ∈ actionKernel τ) :
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.inl G H))) r x = 0 :=
      actionKernel_annihilates_isotypic τ _ hr hx.1
    have hσ (s : ℂ[H]) (hs : s ∈ actionKernel σ) :
        (Representation.asAlgebraHom (ρ.comp (MonoidHom.inr G H))) s x = 0 :=
      actionKernel_annihilates_isotypic σ _ hs hx.2
    exact ⟨quotientOrbitIntertwiner τ σ ρ x hτ hσ,
      quotientOrbitIntertwiner_one τ σ ρ x hτ hσ⟩
  let : FiniteDimensional ℂ F.range := Module.Finite.range F
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end ClassicalFPP
