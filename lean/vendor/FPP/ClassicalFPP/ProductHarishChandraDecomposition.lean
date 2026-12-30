import ClassicalFPP.ProductRationalTensorDecomposition
import ClassicalFPP.ProductPairRestrictions
import ClassicalFPP.ProductSubmoduleHarishChandra
import ClassicalFPP.ProductMultiplicityExistence
import ClassicalFPP.ProductTensorEvaluation
import ClassicalFPP.PairRestrictedDualRestriction

noncomputable section

open Representation WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem submodule_compact_action
    {C L K : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing L] [LieAlgebra ℂ L] [Group K]
    {P : GKCoordinates C L} [P.Presentation] (X : Representations P)
    (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (N : Submodule (jointActionAlgebra ((pointRepresentation X.coaction).comp ε) X.action) X.V)
    (k : K) (n : N) :
    atPoint (ε k).ofConv (jointActionSubmoduleGKModule X ε hε N).coaction n =
      algebraActionRepresentation
        (jointActionCompactHom ((pointRepresentation X.coaction).comp ε) X.action) N k n :=
  Subtype.ext (jointActionSubmodule_atPoint X ε hε N k n)

private theorem tensorFactors_congr
    {C G H g h M : Type*} [CommRing C] [HopfAlgebra ℝ C] [Group G] [Group H]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [AddCommGroup M] [Module ℂ M]
    (ρ π : Representation ℂ G M) (τ ω : Representation ℂ H M)
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ M) (e : h →ₗ⁅ℂ⁆ Module.End ℂ M)
    (ε : H →* WithConv ((ℂ ⊗[ℝ] C) →ₐ[ℂ] ℂ)) (h₁ : ρ = π) (h₂ : τ = ω)
    (c : SMulCommClass (jointActionAlgebra ρ d) (jointActionAlgebra τ e) M)
    (c' : SMulCommClass (jointActionAlgebra π d) (jointActionAlgebra ω e) M)
    (hfac : letI := c;
      ∃ (σ : CompactType C) (N : Submodule (jointActionAlgebra ρ d) M),
        N.restrictScalars ℂ ≤ isotypic ((pointRepresentation σ.action).comp ε) τ ∧
        IsSimpleModule (jointActionAlgebra ρ d) N ∧
        IsSimpleModule (jointActionAlgebra τ e) (N →ₗ[jointActionAlgebra ρ d] M) ∧
        ∃ E : N ⊗[ℂ] (N →ₗ[jointActionAlgebra ρ d] M) ≃ₗ[ℂ] M,
          ∀ v f, E (v ⊗ₜ[ℂ] f) = f v) :
    letI := c';
      ∃ (σ : CompactType C) (N : Submodule (jointActionAlgebra π d) M),
        N.restrictScalars ℂ ≤ isotypic ((pointRepresentation σ.action).comp ε) ω ∧
        IsSimpleModule (jointActionAlgebra π d) N ∧
        IsSimpleModule (jointActionAlgebra ω e) (N →ₗ[jointActionAlgebra π d] M) ∧
        ∃ E : N ⊗[ℂ] (N →ₗ[jointActionAlgebra π d] M) ≃ₗ[ℂ] M,
          ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by
  subst π
  subst ω
  exact hfac

universe u

variable {A₀ A₁ A₂ G H g h : Type u}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (g × h)} [P.Presentation]
  (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g) [Q₁.Presentation] (Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h) [Q₂.Presentation]
  (r₁ : GKCoordinates.CompactRestriction P (leftProductPair (h := h) Q₁))
  (r₂ : GKCoordinates.CompactRestriction P (rightProductPair (g := g) Q₂))
  (X : Representations.{u} P)

set_option allowUnsafeReducibility true in
attribute [local reducible] leftProductPairRestriction rightProductPairRestriction
  SectionFour.pairCoordinateTransport Representations.ofCoaction Langlands.HarishChandra.ofActions

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The Harish-Chandra factorization in Corollary 10.2 for the specified
coordinate product restrictions. Both factors and both intertwining identities
are conclusions; neither restricted ambient module is assumed admissible. -/
theorem product_harishChandra_tensor_decomposition
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (ε : G × H →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (hc : ∀ a, Continuous fun k => (ε k).ofConv a)
    (hc₁ : ∀ a, Continuous fun k => (ε₁ k).ofConv a)
    (h₁ : ∀ k, (ε₁ k).ofConv.comp r₁.coordinate.toAlgHom = (ε (k, 1)).ofConv)
    (h₂ : ∀ l, (ε₂ l).ofConv.comp r₂.coordinate.toAlgHom = (ε (1, l)).ofConv) :
    ∃ (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂),
      Y₁.IsHarishChandra ∧ Y₁.IsIrreducible ∧ Y₂.IsHarishChandra ∧ Y₂.IsIrreducible ∧
      ∃ E : Y₁.V ⊗[ℂ] Y₂.V ≃ₗ[ℂ] X.V,
        (∀ k l v w, E (atPoint (ε₁ k).ofConv Y₁.coaction v ⊗ₜ[ℂ]
          atPoint (ε₂ l).ofConv Y₂.coaction w) =
          atPoint (ε (k, l)).ofConv X.coaction (E (v ⊗ₜ[ℂ] w))) ∧
        (∀ Z Y v w, E (Y₁.action Z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action Y w) =
          X.action (Z, Y) (E (v ⊗ₜ[ℂ] w))) := by
  let X₁ := leftProductPairRestriction Q₁ r₁ X
  let X₂ := rightProductPairRestriction Q₂ r₂ X
  let ρ := (pointRepresentation X.coaction).comp ε
  have he₁ : (pointRepresentation X₁.coaction).comp ε₁ = ρ.comp (MonoidHom.inl G H) := by
    apply MonoidHom.ext
    intro k
    apply LinearMap.ext
    intro m
    change atPoint (ε₁ k).ofConv X₁.coaction m = atPoint (ε (k, 1)).ofConv X.coaction m
    dsimp only [X₁,leftProductPairRestriction]
    rw [SectionFour.pairCoordinateTransport_coaction,SectionFour.pairCoordinate_corestrict_atPoint,h₁] <;> rfl
  have he₂ : (pointRepresentation X₂.coaction).comp ε₂ = ρ.comp (MonoidHom.inr G H) := by
    apply MonoidHom.ext
    intro l
    apply LinearMap.ext
    intro m
    change atPoint (ε₂ l).ofConv X₂.coaction m = atPoint (ε (1, l)).ofConv X.coaction m
    dsimp only [X₂,rightProductPairRestriction]
    rw [SectionFour.pairCoordinateTransport_coaction,SectionFour.pairCoordinate_corestrict_atPoint,h₂] <;> rfl
  dsimp only [ρ] at he₁ he₂
  have ha₁ k Y : atPoint (ε (k, 1)).ofConv P.adjoint (0, Y) = (0, Y) := by
    rw [← h₁ k]
    exact leftProductPairRestriction_mixed_adjoint Q₁ r₁ (ε₁ k).ofConv Y
  have ha₂ l Z : atPoint (ε (1, l)).ofConv P.adjoint (Z, 0) = (Z, 0) := by
    rw [← h₂ l]
    exact rightProductPairRestriction_mixed_adjoint Q₂ r₂ (ε₂ l).ofConv Z
  let A : Subalgebra ℂ (Module.End ℂ X.V) := jointActionAlgebra ((pointRepresentation X₁.coaction).comp ε₁) X₁.action
  let B : Subalgebra ℂ (Module.End ℂ X.V) := jointActionAlgebra ((pointRepresentation X₂.coaction).comp ε₂) X₂.action
  have eA : A = jointActionAlgebra (ρ.comp (MonoidHom.inl G H))
      (X.action.comp (LieHom.inl ℂ g h)) :=
    congrArg (fun a : Representation ℂ G X.V ↦
      jointActionAlgebra a (X.action.comp (LieHom.inl ℂ g h))) he₁
  have eB : B = jointActionAlgebra (ρ.comp (MonoidHom.inr G H))
      (X.action.comp (LieHom.inr ℂ g h)) :=
    congrArg (fun a : Representation ℂ H X.V ↦
      jointActionAlgebra a (X.action.comp (LieHom.inr ℂ g h))) he₂
  let : SMulCommClass A B X.V := by
    rw [eA,eB]
    exact product_jointActionAlgebras_smulCommClass X ε ha₁ ha₂
  let κ₁ : G →* A := jointActionCompactHom ((pointRepresentation X₁.coaction).comp ε₁) X₁.action
  let κ₂ : H →* B := jointActionCompactHom ((pointRepresentation X₂.coaction).comp ε₂) X₂.action
  have hfac := product_rational_tensor_decomposition X ε hε hc hX hadm ha₁ ha₂
    r₁.coordinate r₂.coordinate ε₁ ε₂ hε₁ hε₂ hc₁ h₁ h₂
  obtain ⟨σ, (N : Submodule A X.V), hNσ, hN, hH,
      (E : N ⊗[ℂ] (N →ₗ[A] X.V) ≃ₗ[ℂ] X.V), hE⟩ := tensorFactors_congr
    (ρ.comp (MonoidHom.inl G H)) ((pointRepresentation X₁.coaction).comp ε₁)
    (ρ.comp (MonoidHom.inr G H)) ((pointRepresentation X₂.coaction).comp ε₂)
    X₁.action X₂.action ε₂ he₁.symm he₂.symm
    (product_jointActionAlgebras_smulCommClass X ε ha₁ ha₂)
    (inferInstance : SMulCommClass A B X.V) hfac
  let : AddCommGroup N := Submodule.addCommGroup N
  let : Module ℂ N := Submodule.module' N
  let : Module A N := Submodule.module N
  let : IsScalarTower ℂ A N := Submodule.isScalarTower N
  let : IsSimpleModule A N := hN
  let : IsSimpleModule B (N →ₗ[A] X.V) := hH
  have hk₁ k (m : X.V) : κ₁ k • m = ρ (k, 1) m :=
    congrArg (fun π : Representation ℂ G X.V => π k m) he₁
  have hk₂ l (m : X.V) : κ₂ l • m = ρ (1, l) m :=
    congrArg (fun π : Representation ℂ H X.V => π l m) he₂
  let Y₁ := jointActionSubmoduleGKModule X₁ ε₁ hε₁ N
  have hHC₁ : Y₁.IsHarishChandra :=
    @jointActionSubmodule_isHarishChandra A₀ A₁ G H g _ _ _ _ _ _ _ _ Q₁ _ X₁ ε₁ hε₁ N hN
      _ _ _ _ _ _ (Fin σ.dim → ℂ) _ _ _ X.coaction hadm ε hε hc
      hk₁ ((pointRepresentation σ.action).comp ε₂) (by simpa only [he₂] using hNσ)
  have hI₁ : Y₁.IsIrreducible := @jointActionSubmodule_irreducible _ g G _ _ _ _ _ Q₁ _ X₁ ε₁ hε₁ N hN
  have hd₁ := submodule_compact_action X₁ ε₁ hε₁ N
  let d₁ : RationalRepresentation A₁ N := Y₁.coaction
  letI : Module A X₂.V := (inferInstance : Module A X.V)
  letI : IsScalarTower ℂ A X₂.V := (inferInstance : IsScalarTower ℂ A X.V)
  letI hcomm₂ : SMulCommClass A
      (jointActionAlgebra ((pointRepresentation X₂.coaction).comp ε₂) X₂.action) X₂.V :=
    (inferInstance : SMulCommClass A B X.V)
  obtain ⟨v, hv, hHC₂, hI₂⟩ :=
    @exists_irreducible_harishChandra_multiplicityFactor A₀ A₁ A₂ G H A N h
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN Q₂ _ X₂ _ _ ε₂ hε₂ hcomm₂ hH
      _ _ _ _ _ _ d₁ ε₁ κ₁ hd₁ X.coaction hadm ε hε hc hk₁ hk₂
  let Y₂ := multiplicityGK (A := A) (V := N) X₂ ε₂ hε₂ v hv
  let d₂ : RationalRepresentation A₂ (N →ₗ[A] X.V) := Y₂.coaction
  have hK (k : G) (l : H) (n : N) (f : N →ₗ[A] X.V) :
      E (atPoint (ε₁ k).ofConv d₁ n ⊗ₜ[ℂ] atPoint (ε₂ l).ofConv d₂ f) =
        ρ (k, l) (E (n ⊗ₜ[ℂ] f)) := by
    have ht := (productTensorEvaluationIntertwiner (A := A) (B := B) (V := N) (M := X.V)
      E hE ρ κ₁ κ₂ hk₁ hk₂).isIntertwining _ _ (k, l) (n ⊗ₜ[ℂ] f)
    change E (algebraActionRepresentation κ₁ N k n ⊗ₜ[ℂ]
      algebraActionRepresentation κ₂ (N →ₗ[A] X.V) l f) = ρ (k, l) (E (n ⊗ₜ[ℂ] f)) at ht
    exact (congrArg₂ (fun n f => E (n ⊗ₜ[ℂ] f)) (hd₁ k n)
      (multiplicityGK_atPoint (A := A) (V := N) X₂ ε₂ hε₂ v hv l f)).trans ht
  let α₁ : g →ₗ⁅ℂ⁆ Module.End ℂ N :=
    jointActionModuleLieHom ((pointRepresentation X₁.coaction).comp ε₁) X₁.action N
  let α₂ : h →ₗ⁅ℂ⁆ Module.End ℂ (N →ₗ[A] X.V) :=
    Y₂.action
  have hL (Z : g) (Y : h) (n : N) (f : N →ₗ[A] X.V) :
      E (α₁ Z n ⊗ₜ[ℂ] f + n ⊗ₜ[ℂ] α₂ Y f) =
        X.action (Z, Y) (E (n ⊗ₜ[ℂ] f)) := by
    let a (T : g) : A := ⟨X₁.action T, Algebra.subset_adjoin (Or.inr ⟨T, rfl⟩)⟩
    let b (T : h) : B := ⟨X₂.action T, Algebra.subset_adjoin (Or.inr ⟨T, rfl⟩)⟩
    have ht := productTensorEvaluation_lie_tmul (A := A) (B := B) (V := N) (M := X.V) (g := g) (h := h)
      E hE X.action a b (fun _ _ => rfl) (fun _ _ => rfl) Z Y n f
    exact ht
  exact ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, E, hK, hL⟩

end ClassicalFPP
