import ClassicalFPP.ProductJointActions
import ClassicalFPP.CompactTensorDecomposition
import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.CompactHopfIntegral
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

noncomputable section

open Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem occurring_compact_isotypic_ne_bot
    {A₀ K M : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [Group K]
    [AddCommGroup M] [Module ℂ M] (c : RationalRepresentation A₀ M)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (τ : CompactType A₀) (hτ : τ.Occurs c) :
    isotypic ((pointRepresentation τ.action).comp ε) ((pointRepresentation c).comp ε) ≠ ⊥ := by
  rw [(restriction_isotypic ε hε τ.action c).trans (τ.evaluation_range c)]
  exact Submodule.nontrivial_iff_ne_bot.mp (τ.isotypic_nontrivial_of_occurs c hτ)

private theorem atPoint_corestrict
    {C D M : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup M] [Module ℂ M] (c : TauCeti.Comodule ℂ C M)
    (r : C →ₐc[ℂ] D) (p : D →ₐ[ℂ] ℂ) (m : M) :
    atPoint p (letI := c; TauCeti.Comodule.Corestrict r.toCoalgHom) m =
      atPoint (p.comp r.toAlgHom) c m := by
  let _ := c
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (c.coact m)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

universe u

variable {A₀ A₁ A₂ G H : Type u} {g h : Type*}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (g × h)} [P.Presentation] (X : Representations.{u} P)
  (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))

set_option quotPrecheck false
local notation "ρ[" X "," ε "]" => (pointRepresentation (X).coaction).comp (ε)
local notation "A[" X "," ε "]" =>
  jointActionAlgebra (ρ[X, ε].comp (MonoidHom.inl G H)) ((X).action.comp (LieHom.inl ℂ g h))
local notation "B[" X "," ε "]" =>
  jointActionAlgebra (ρ[X, ε].comp (MonoidHom.inr G H)) ((X).action.comp (LieHom.inr ℂ g h))

/-- The original irreducible admissible product module has an algebraic tensor
decomposition into simple factor modules. The coordinate restrictions give
rational compact actions, which supply the occurring types and compact complete reducibility;
ambient admissibility supplies the finite joint intersection. -/
theorem product_rational_tensor_decomposition
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hc : ∀ a, Continuous fun k => (ε k).ofConv a)
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (ha₁ : ∀ k Y, atPoint (ε (k, 1)).ofConv P.adjoint (0, Y) = (0, Y))
    (ha₂ : ∀ l Z, atPoint (ε (1, l)).ofConv P.adjoint (Z, 0) = (Z, 0))
    (r₁ : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] (ℂ ⊗[ℝ] A₁))
    (r₂ : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] (ℂ ⊗[ℝ] A₂))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc₁ : ∀ a, Continuous fun k => (ε₁ k).ofConv a)
    (h₁ : ∀ k, (ε₁ k).ofConv.comp r₁.toAlgHom = (ε (k, 1)).ofConv)
    (h₂ : ∀ l, (ε₂ l).ofConv.comp r₂.toAlgHom = (ε (1, l)).ofConv) :
    let := product_jointActionAlgebras_smulCommClass X ε ha₁ ha₂
    ∃ (σ : CompactType A₂) (N : Submodule A[X, ε] X.V),
      N.restrictScalars ℂ ≤ isotypic ((pointRepresentation σ.action).comp ε₂)
        (ρ[X, ε].comp (MonoidHom.inr G H)) ∧
      IsSimpleModule A[X, ε] N ∧ IsSimpleModule B[X, ε] (N →ₗ[A[X, ε]] X.V) ∧
      ∃ E : N ⊗[ℂ] (N →ₗ[A[X, ε]] X.V) ≃ₗ[ℂ] X.V, ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by
  let := product_jointActionAlgebras_smulCommClass X ε ha₁ ha₂
  let : Nontrivial X.V := hX.1
  let _ := X.coaction
  let c₁ : RationalRepresentation A₁ X.V := by
    let _ := X.coaction
    exact TauCeti.Comodule.Corestrict r₁.toCoalgHom
  let c₂ : RationalRepresentation A₂ X.V := by
    let _ := X.coaction
    exact TauCeti.Comodule.Corestrict r₂.toCoalgHom
  have ht : ∃ τ : CompactType A₁, τ.Occurs c₁ :=
    @exists_occurring_compactType A₁ X.V _ _ _ _ hX.1 c₁
  obtain ⟨τ, hτ⟩ := ht
  have hu : ∃ σ : CompactType A₂, σ.Occurs c₂ :=
    @exists_occurring_compactType A₂ X.V _ _ _ _ hX.1 c₂
  obtain ⟨σ, hσ⟩ := hu
  let δ := (pointRepresentation τ.action).comp ε₁
  let η := (pointRepresentation σ.action).comp ε₂
  let κ₁ := jointActionCompactHom (ρ[X, ε].comp (MonoidHom.inl G H))
    (X.action.comp (LieHom.inl ℂ g h))
  let κ₂ := jointActionCompactHom (ρ[X, ε].comp (MonoidHom.inr G H))
    (X.action.comp (LieHom.inr ℂ g h))
  have hk₁ : algebraActionRepresentation κ₁ X.V = ρ[X, ε].comp (MonoidHom.inl G H) := by
    ext k m
    rfl
  have hk₂ : algebraActionRepresentation κ₂ X.V = ρ[X, ε].comp (MonoidHom.inr G H) := by
    ext l m
    rfl
  have he₁ : (pointRepresentation c₁).comp ε₁ = ρ[X, ε].comp (MonoidHom.inl G H) := by
    apply MonoidHom.ext
    intro k
    exact LinearMap.ext fun m => (atPoint_corestrict X.coaction r₁ (ε₁ k).ofConv m).trans
      (congrArg (fun p => atPoint p X.coaction m) (h₁ k))
  have he₂ : (pointRepresentation c₂).comp ε₂ = ρ[X, ε].comp (MonoidHom.inr G H) := by
    apply MonoidHom.ext
    intro l
    exact LinearMap.ext fun m => (atPoint_corestrict X.coaction r₂ (ε₂ l).ofConv m).trans
      (congrArg (fun p => atPoint p X.coaction m) (h₂ l))
  have hs := restriction_semisimple ε₁ hε₁
    (CompactHecke.isLinearlyReductive_of_compactPoints ε₁ hc₁ hε₁) c₁
  rw [he₁] at hs
  have ht := occurring_compact_isotypic_ne_bot c₁ ε₁ hε₁ τ hτ
  have hu := occurring_compact_isotypic_ne_bot c₂ ε₂ hε₂ σ hσ
  rw [he₁] at ht
  rw [he₂] at hu
  let : IsIrreducible δ := restriction_irreducible ε₁ hε₁ τ.action τ.simple
  let : FiniteDimensional ℂ ↥(isotypic δ (algebraActionRepresentation κ₁ X.V) ⊓
      isotypic η (algebraActionRepresentation κ₂ X.V)) := by
    rw [hk₁, hk₂]
    exact finite_jointIsotypic_of_compact_admissible X.coaction hadm ε hε hc δ η
  rw [← hk₁] at hs ht
  rw [← hk₂] at hu
  refine ⟨σ, ?_⟩
  simpa only [hk₂] using
    tensor_decomposition_of_finite_compact_isotypic_intersection κ₁ κ₂ hs
      (product_jointActionAlgebras_irreducible X ε hε hX) δ η ht hu

end ClassicalFPP
