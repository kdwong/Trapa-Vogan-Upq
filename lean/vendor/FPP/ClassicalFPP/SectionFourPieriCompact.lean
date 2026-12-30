import Mathlib
import ClassicalFPP.SectionFourPieriOccurrence
import ClassicalFPP.SeparatingPointRestriction
import ClassicalFPP.RationalFirstLevel
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationIrreducibility

/-! Rational compact intertwining maps from the actual differentiated
matrix actions. The connected-group comparison and point separation
refer to the original rational representations. -/

noncomputable section
open Representation Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct Manifold ContDiff

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance pieriRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private local instance pieriRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

private local instance pieriScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  {n : ℕ} {B U W T : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup T] [Module ℂ T]

theorem MatrixTensorIntertwiner.intertwines_original_group
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U}
    {σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W}
    {τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T}
    (f : MatrixTensorIntertwiner ρ σ τ)
    (hT : Module.Finite ℂ T) (hF : Module.Finite ℂ (U ⊗[ℂ] W))
    (α : Representation ℂ K T) (β : Representation ℂ K (U ⊗[ℂ] W))
    (hα : IsSmoothFiniteRepresentation (I := I) hT α)
    (hβ : IsSmoothFiniteRepresentation (I := I) hF β)
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hαmatrix : ∀ A, complexifiedFiniteRepresentationLieHom hT α hα (c.symm A) = τ A)
    (hβmatrix : ∀ A, complexifiedFiniteRepresentationLieHom hF β hβ (c.symm A) =
      matrixTensorLieHom ρ σ A) :
    ∀ k t, f.toLinearMap (α k t) = β k (f.toLinearMap t) := by
  apply isIntertwining_of_finiteRepresentationDifferential hT hF α β hα hβ f.toLinearMap
  intro X t
  have h := f.intertwines (c ((1 : ℂ) ⊗ₜ[ℝ] X)) t
  rw [← hαmatrix, ← matrixTensorLieHom_apply, ← hβmatrix] at h
  simpa only [c.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
    complexifiedFiniteRepresentationDifferential_tmul, one_smul] using h

def MatrixTensorIntertwiner.rationalMap
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U}
    {σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W}
    {τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T}
    (f : MatrixTensorIntertwiner ρ σ τ)
    (cT : TauCeti.Comodule ℂ B T) (cF : TauCeti.Comodule ℂ B (U ⊗[ℂ] W))
    (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hT : Module.Finite ℂ T) (hF : Module.Finite ℂ (U ⊗[ℂ] W))
    (hα : IsSmoothFiniteRepresentation (I := I) hT ((pointRepresentation cT).comp ε))
    (hβ : IsSmoothFiniteRepresentation (I := I) hF ((pointRepresentation cF).comp ε))
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hαmatrix : ∀ A, complexifiedFiniteRepresentationLieHom hT
      ((pointRepresentation cT).comp ε) hα (c.symm A) = τ A)
    (hβmatrix : ∀ A, complexifiedFiniteRepresentationLieHom hF
      ((pointRepresentation cF).comp ε) hβ (c.symm A) = matrixTensorLieHom ρ σ A) :
    letI := cT
    letI := cF
    TauCeti.Comodule.Hom ℂ B T (U ⊗[ℂ] W) := by
  letI := cT
  letI := cF
  refine ⟨f.toLinearMap, ?_⟩
  apply colinear_of_separatingPoints (fun k ↦ (ε k).ofConv) hε f.toLinearMap
  exact f.intertwines_original_group hT hF ((pointRepresentation cT).comp ε)
    ((pointRepresentation cF).comp ε) hα hβ c hαmatrix hβmatrix

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]

def compactPieriTensorCoaction (δ : CompactType A₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (cW : RationalRepresentation A₀ W) :
    RationalRepresentation A₀ ((Fin δ.dim → ℂ) ⊗[ℂ] W) :=
  letI := δ.action
  letI := cW
  TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) W

theorem compact_pieri_tensor_occurs_of_matrix_intertwiner
    (δ η : CompactType A₀) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (cW : RationalRepresentation A₀ W)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin δ.dim → ℂ))
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin η.dim → ℂ))
    (f : MatrixTensorIntertwiner ρ σ τ) (hf : f.toLinearMap ≠ 0)
    (hα : IsSmoothFiniteRepresentation (I := I) inferInstance ((pointRepresentation η.action).comp ε))
    (hβ : IsSmoothFiniteRepresentation (I := I) inferInstance
      ((pointRepresentation (compactPieriTensorCoaction δ cW)).comp ε))
    (c : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hαmatrix : ∀ A, complexifiedFiniteRepresentationLieHom inferInstance
      ((pointRepresentation η.action).comp ε) hα (c.symm A) = τ A)
    (hβmatrix : ∀ A, complexifiedFiniteRepresentationLieHom inferInstance
      ((pointRepresentation (compactPieriTensorCoaction δ cW)).comp ε) hβ (c.symm A) =
      matrixTensorLieHom ρ σ A) :
    η.Occurs (compactPieriTensorCoaction δ cW) := by
  let F := f.rationalMap η.action (compactPieriTensorCoaction δ cW) ε hε
    inferInstance inferInstance hα hβ c hαmatrix hβmatrix
  exact ⟨F, hf⟩

end ClassicalFPP.SectionFour
