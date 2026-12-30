import ClassicalFPP.ProductMultiplicityPair
import ClassicalFPP.ProductMultiplicityBounds
import ClassicalFPP.PairSubquotients

noncomputable section

open Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

set_option quotPrecheck false

attribute [local instance 100] LieRing.ofAssociativeRing

section Submodule

variable {C g K : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [Group K]
  {P : GKCoordinates C g} [P.Presentation] (X : Representations P)
  (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k => (ε k).ofConv)

set_option quotPrecheck false
local notation "ρ[" X "," ε "]" => (pointRepresentation (X).coaction).comp (ε)
local notation "J[" X "," ε "]" => jointActionAlgebra ρ[X, ε] (X).action
local notation "κ[" X "," ε "]" => jointActionCompactHom ρ[X, ε] (X).action

variable (N : Submodule J[X, ε] X.V)

/-- A joint-action submodule is rational and Lie-stable. -/
@[instance_reducible] def jointActionStableSubmodule : X.StableSubmodule := by
  let _ := X.coaction
  exact ⟨subcomoduleOfSeparatingPoints (fun k => (ε k).ofConv) hε X.coaction
    (N.restrictScalars ℂ) (fun k _ hx => N.smul_mem (κ[X, ε] k) hx),
    fun Z _ hx => N.smul_mem ⟨X.action Z, Algebra.subset_adjoin (Or.inr ⟨Z, rfl⟩)⟩ hx⟩

/-- The first factor in Corollary 10.2, with the inherited pair actions. -/
abbrev jointActionSubmoduleGKModule : Representations P :=
  (jointActionStableSubmodule X ε hε N).asGK

theorem jointActionSubmodule_atPoint (k : K) (n : N) :
    N.subtype (atPoint (ε k).ofConv (jointActionSubmoduleGKModule X ε hε N).coaction n) =
      atPoint (ε k).ofConv X.coaction n := by
  let _ := X.coaction
  let S := jointActionStableSubmodule X ε hε N
  change N.subtype (atPoint (ε k).ofConv S.asGK.coaction n) = _
  rw [S.coaction_asGK]
  exact (atPoint_natural (ε k).ofConv S.carrier.subtype.toLinearMap
    S.carrier.subtype.map_coact n).symm

theorem jointActionSubmodule_irreducible [IsSimpleModule J[X, ε] N] :
    (jointActionSubmoduleGKModule X ε hε N).IsIrreducible := by
  let Y := jointActionSubmoduleGKModule X ε hε N
  let _ := Y.coaction
  let : Nontrivial N := IsSimpleModule.nontrivial J[X, ε] N
  constructor
  · change Nontrivial N
    infer_instance
  intro S hS
  have hs := (isSimpleModule_jointActionModule_iff ρ[X, ε] X.action (W := N)).mp
    (inferInstance : IsSimpleModule J[X, ε] N)
  have hK (k : K) (n : N) (hn : n ∈ S) : κ[X, ε] k • n ∈ S := by
    have he : κ[X, ε] k • n = atPoint (ε k).ofConv Y.coaction n :=
      Subtype.ext (jointActionSubmodule_atPoint X ε hε N k n).symm
    rw [he]
    exact S.rid_lTensor_coact_mem (ε k).ofConv.toLinearMap hn
  rcases hs S.toSubmodule hK (fun Z n hn => hS Z n hn) with h | h
  · left
    exact TauCeti.Subcomodule.ext fun n => by
      change n ∈ S.toSubmodule ↔ n ∈ (⊥ : Submodule ℂ N)
      rw [h]
      rfl
  · right
    exact TauCeti.Subcomodule.ext fun n => by
      change n ∈ S.toSubmodule ↔ n ∈ (⊤ : Submodule ℂ N)
      rw [h]
      rfl

theorem jointActionSubmodule_finitelyGenerated [IsSimpleModule J[X, ε] N] :
    IsFinitelyGeneratedLieAction (jointActionSubmoduleGKModule X ε hε N).action :=
  Representations.finite_of_simple _ (jointActionSubmodule_irreducible X ε hε N)

end Submodule

section Admissibility

universe u

variable {A₀ A₁ G H : Type u} {g : Type*}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [Group G] [Group H] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [P.Presentation] (X : Representations.{u} P)
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)

local notation "J[" X "," ε "]" =>
  jointActionAlgebra ((pointRepresentation (X).coaction).comp (ε)) (X).action

variable (N : Submodule J[X, ε₁] X.V) [IsSimpleModule J[X, ε₁] N]
  [TopologicalSpace (G × H)] [IsTopologicalGroup (G × H)]
  [T2Space (G × H)] [CompactSpace (G × H)] [MeasurableSpace (G × H)] [BorelSpace (G × H)]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- A simple first-factor submodule contained in a fixed second compact type
is Harish-Chandra. The single-factor ambient restriction need not be admissible. -/
theorem jointActionSubmodule_isHarishChandra
    (c : RationalRepresentation A₀ X.V) (hadm : HasFiniteMultiplicities c)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hc : ∀ a, Continuous fun k => (ε k).ofConv a)
    (h₁ : ∀ k m, atPoint (ε₁ k).ofConv X.coaction m = atPoint (ε (k, 1)).ofConv c m)
    (σ : Representation ℂ H U)
    (hN : N.restrictScalars ℂ ≤
      isotypic σ (((pointRepresentation c).comp ε).comp (MonoidHom.inr G H))) :
    (jointActionSubmoduleGKModule X ε₁ hε₁ N).IsHarishChandra := by
  rw [Representations.isHarishChandra_iff]
  refine ⟨jointActionSubmodule_finitelyGenerated X ε₁ hε₁ N, ?_⟩
  let Y := jointActionSubmoduleGKModule X ε₁ hε₁ N
  let _ := Y.coaction
  intro n τ _
  let _ := τ
  let π := (pointRepresentation τ).comp ε₁
  let ρ := (pointRepresentation c).comp ε
  let ρ' := ρ.comp (MulEquiv.prodComm : H × G ≃* G × H).toMonoidHom
  let : FiniteDimensional ℂ ↥(isotypic π (ρ.comp (MonoidHom.inl G H)) ⊓
      isotypic σ (ρ.comp (MonoidHom.inr G H))) :=
    finite_jointIsotypic_of_compact_admissible c hadm ε hε hc π σ
  let : FiniteDimensional ℂ ↥(isotypic σ (ρ'.comp (MonoidHom.inl H G)) ⊓
      isotypic π (ρ'.comp (MonoidHom.inr H G))) := by
    change FiniteDimensional ℂ ↥(isotypic σ (ρ.comp (MonoidHom.inr G H)) ⊓
      isotypic π (ρ.comp (MonoidHom.inl G H)))
    rw [inf_comm]
    infer_instance
  let j : IntertwiningMap ((pointRepresentation Y.coaction).comp ε₁)
      (ρ'.comp (MonoidHom.inr H G)) :=
    ⟨N.subtype.restrictScalars ℂ, fun k => LinearMap.ext fun v => by
      change N.subtype (atPoint (ε₁ k).ofConv Y.coaction v) = atPoint (ε (k, 1)).ofConv c (N.subtype v)
      exact (jointActionSubmodule_atPoint X ε₁ hε₁ N k v).trans (h₁ k (N.subtype v))⟩
  let : Module.Finite ℂ (IntertwiningMap π ((pointRepresentation Y.coaction).comp ε₁)) :=
    finite_intertwining_of_joint_isotypic_embedding σ π ρ' _ j N.subtype_injective
      (by rintro m ⟨v, rfl⟩; exact hN v.property)
  exact Module.Finite.equiv (restrictionHomEquiv ε₁ hε₁ τ Y.coaction).symm

end Admissibility

end ClassicalFPP
