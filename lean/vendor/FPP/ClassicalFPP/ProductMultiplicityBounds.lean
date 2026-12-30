import ClassicalFPP.RationalJointIsotypic
import ClassicalFPP.ProductMultiplicityCoaction

noncomputable section

open Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

section Isotypic

variable {G U V M : Type*} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]

theorem product_intertwiner_mem_isotypic (τ : Representation ℂ G U)
    {ρ : Representation ℂ G V} {π : Representation ℂ G M}
    (f : IntertwiningMap ρ π) {v : V} (hv : v ∈ isotypic τ ρ) :
    f v ∈ isotypic τ π := by
  obtain ⟨t, rfl⟩ := hv
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs => simpa only [map_add] using Submodule.add_mem _ ht hs
  | tmul g u => exact ⟨f.comp g ⊗ₜ[ℂ] u, rfl⟩

end Isotypic

section Embedding

variable {G H U T M Z : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup Z] [Module ℂ Z]

/-- An injective factor map whose image has a fixed first compact type bounds
each second-factor multiplicity by the finite joint-isotypic intersection. -/
theorem finite_intertwining_of_joint_isotypic_embedding
    (τ : Representation ℂ G U) (σ : Representation ℂ H T)
    (ρ : Representation ℂ (G × H) M) (η : Representation ℂ H Z)
    (j : IntertwiningMap η (ρ.comp (MonoidHom.inr G H))) (hj : Function.Injective j)
    (hr : j.toLinearMap.range ≤ isotypic τ (ρ.comp (MonoidHom.inl G H)))
    [FiniteDimensional ℂ ↥(isotypic τ (ρ.comp (MonoidHom.inl G H)) ⊓
      isotypic σ (ρ.comp (MonoidHom.inr G H)))] :
    Module.Finite ℂ (IntertwiningMap σ η) := by
  let E := isotypic τ (ρ.comp (MonoidHom.inl G H)) ⊓
    isotypic σ (ρ.comp (MonoidHom.inr G H))
  let L : IntertwiningMap σ η →ₗ[ℂ] (T →ₗ[ℂ] E) :=
    { toFun := fun f => (j.toLinearMap.comp f.toLinearMap).codRestrict E
        (fun t => ⟨hr ⟨f t, rfl⟩, ⟨j.comp f ⊗ₜ[ℂ] t, rfl⟩⟩)
      map_add' := fun f g => by
        apply LinearMap.ext
        intro t
        apply Subtype.ext
        exact j.map_add (f t) (g t)
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro t
        apply Subtype.ext
        exact j.map_smul c (f t) }
  apply Module.Finite.of_injective L
  intro f g h
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro t
  apply hj
  exact congrArg (fun a : T →ₗ[ℂ] E => (a t).val) h

end Embedding

section Multiplicity

variable {G H U T A B V M : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]
  [AddCommGroup M] [Module ℂ M] [Module A M] [Module B M]
  [IsScalarTower ℂ A M] [IsScalarTower ℂ B M] [SMulCommClass A B M]

/-- Compact multiplicities of the multiplicity factor are finite once the
ambient joint-isotypic intersection is finite. -/
theorem finite_moduleHom_multiplicity_of_joint_isotypic
    (τ : Representation ℂ G U) (σ : Representation ℂ H T) (ρ : Representation ℂ (G × H) M)
    (κ₁ : G →* A) (κ₂ : H →* B)
    (h₁ : ∀ g m, κ₁ g • m = ρ (g, 1) m) (h₂ : ∀ h m, κ₂ h • m = ρ (1, h) m)
    (v : V) (hv : v ≠ 0) (hvτ : v ∈ isotypic τ (algebraActionRepresentation κ₁ V))
    [FiniteDimensional ℂ ↥(isotypic τ (ρ.comp (MonoidHom.inl G H)) ⊓
      isotypic σ (ρ.comp (MonoidHom.inr G H)))] :
    Module.Finite ℂ (IntertwiningMap σ (algebraActionRepresentation κ₂ (V →ₗ[A] M))) := by
  let j : IntertwiningMap (algebraActionRepresentation κ₂ (V →ₗ[A] M))
      (ρ.comp (MonoidHom.inr G H)) :=
    ⟨(moduleHomEvaluation (A := A) (B := B) (M := M) v).restrictScalars ℂ,
      fun h => LinearMap.ext fun f => h₂ h (f v)⟩
  apply finite_intertwining_of_joint_isotypic_embedding τ σ ρ _ j
    (moduleHomEvaluation_injective (A := A) (B := B) (M := M) hv)
  rintro m ⟨f, rfl⟩
  let F : IntertwiningMap (algebraActionRepresentation κ₁ V) (ρ.comp (MonoidHom.inl G H)) :=
    ⟨f.restrictScalars ℂ, fun g => LinearMap.ext fun x => by
      change f (κ₁ g • x) = ρ (g, 1) (f x)
      rw [f.map_smul, h₁]⟩
  exact product_intertwiner_mem_isotypic τ F hvτ

end Multiplicity

section Rational

universe u

variable {A₀ A₂ G H V M A B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]
  [AddCommGroup M] [Module ℂ M] [Module A M] [Module B M]
  [IsScalarTower ℂ A M] [IsScalarTower ℂ B M] [SMulCommClass A B M]
  [TopologicalSpace (G × H)] [IsTopologicalGroup (G × H)]
  [T2Space (G × H)] [CompactSpace (G × H)] [MeasurableSpace (G × H)] [BorelSpace (G × H)]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The multiplicity factor inherits rational compact admissibility from the
ambient product module. This is the admissibility assertion in Corollary 10.2. -/
theorem moduleHom_hasFiniteMultiplicities
    (c : RationalRepresentation A₀ M) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hc : ∀ a, Continuous fun k => (ε k).ofConv a)
    (κ₁ : G →* A) (κ₂ : H →* B)
    (h₁ : ∀ g m, κ₁ g • m = atPoint (ε (g, 1)).ofConv c m)
    (h₂ : ∀ h m, κ₂ h • m = atPoint (ε (1, h)).ofConv c m)
    (τ : Representation ℂ G U) (v : V) (hv : v ≠ 0)
    (hvτ : v ∈ isotypic τ (algebraActionRepresentation κ₁ V))
    (d : RationalRepresentation A₂ (V →ₗ[A] M))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun k => (ε₂ k).ofConv)
    (hd : ∀ h f, atPoint (ε₂ h).ofConv d f = κ₂ h • f) :
    HasFiniteMultiplicities d := by
  let _ := d
  have he : (pointRepresentation d).comp ε₂ =
      algebraActionRepresentation κ₂ (V →ₗ[A] M) := by
    apply MonoidHom.ext
    intro h
    apply LinearMap.ext
    intro f
    exact hd h f
  intro n σ _
  let _ := σ
  let π := (pointRepresentation σ).comp ε₂
  let : FiniteDimensional ℂ ↥(isotypic τ (((pointRepresentation c).comp ε).comp (MonoidHom.inl G H)) ⊓
      isotypic π (((pointRepresentation c).comp ε).comp (MonoidHom.inr G H))) :=
    finite_jointIsotypic_of_compact_admissible c hadm ε hε hc τ π
  let : Module.Finite ℂ (IntertwiningMap π (algebraActionRepresentation κ₂ (V →ₗ[A] M))) :=
    finite_moduleHom_multiplicity_of_joint_isotypic τ π ((pointRepresentation c).comp ε)
      κ₁ κ₂ h₁ h₂ v hv hvτ
  let : Module.Finite ℂ (IntertwiningMap π ((pointRepresentation d).comp ε₂)) := by
    rw [he]
    infer_instance
  exact Module.Finite.equiv (restrictionHomEquiv ε₂ hε₂ σ d).symm

end Rational

end ClassicalFPP
