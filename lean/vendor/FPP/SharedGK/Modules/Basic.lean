import ClassicalFPP.ClassicalGroup
import SharedGK.Modules.Admissibility
import SharedGK.Modules.Representations

/-! # Algebraic representations in a specified system of coordinates

The group, its Lie algebra embedding and the two actions are those of the
given Harish–Chandra pair. The rational action has a unique coefficient
map into the tensor product with the specified coordinate ring.
-/

noncomputable section

open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [class] GKCoordinates.Presentation

section CompactCoordinates

variable {A₀ g₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V]

/-- A complex rational representation of the compact algebraic group is
a right comodule for its complex coordinate algebra. -/
abbrev RationalRepresentation (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]
    (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V

/-- Coordinates of the ambient algebraic Harish–Chandra pair. -/
abbrev CartanPair.pairCoordinates (P : CartanPair A₀ g₀) :
    GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀) where
  inclusion := P.inclusion
  adjoint := P.adjoint

/-- Each compact type has finite multiplicity in the rational action. -/
abbrev HasFiniteMultiplicities (ρ : RationalRepresentation A₀ V) : Prop :=
  FiniteTypeMultiplicities ρ

end CompactCoordinates

universe u

variable {A g V : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

namespace GKCoordinates

variable (P : GKCoordinates A g) [R : P.Presentation] (c : TauCeti.Comodule ℂ A V)
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

abbrev Compatible : Prop := IsGKModule R.pair (R.action c) σ

abbrev HarishChandra : Prop := IsHarishChandraModule R.pair (R.action c) σ

theorem compatible_iff : P.Compatible c σ ↔ P.Equations c σ :=
  R.isGKModule_iff c σ

theorem harishChandra_iff : P.HarishChandra c σ ↔
    P.Compatible c σ ∧ FiniteTypeMultiplicities c ∧ IsFinitelyGeneratedLieAction σ :=
  and_congr_right fun _ ↦ and_congr_left fun _ ↦ R.multiplicities_iff c

variable {P}

omit R in
theorem Presentation.action_injective (S : P.Presentation) :
    Function.Injective (S.action (V := V)) := by
  intro c d h
  apply TauCeti.Comodule.ext
  refine LinearMap.ext fun v ↦ RationalComodule.tensor_eq_of_separating_functionals
    (fun p : A →ₐ[ℂ] ℂ ↦ p.toLinearMap) S.separates ?_
  intro p
  obtain ⟨k, rfl⟩ := S.point_surjective p
  exact ((S.action_apply c k v).symm.trans
    (LinearMap.congr_fun (DFunLike.congr_fun h k) v)).trans (S.action_apply d k v)

end GKCoordinates

/-- Notation for the shared abelian category of the specified pair. -/
abbrev Representations (P : GKCoordinates A g) [R : P.Presentation] := GK.{u} R.pair

namespace Representations

variable {P : GKCoordinates A g} [R : P.Presentation] (X : Representations.{u} P)

abbrev action := X.lieAction

/-- The coefficient map of the given action, in the specified ring. -/
@[instance_reducible] def coaction : TauCeti.Comodule ℂ A X.V :=
  (R.exists_coaction X.isGK.1).choose

abbrev coact : X.V →ₗ[ℂ] X.V ⊗[ℂ] A := X.coaction.coact

theorem action_coaction : R.action X.coaction = X.compactAction :=
  (R.exists_coaction X.isGK.1).choose_spec

theorem compatible : P.Compatible X.coaction X.action := by
  unfold GKCoordinates.Compatible
  rw [action_coaction]
  exact X.isGK

theorem differential :
    letI := X.coaction
    ∀ D, X.action (P.inclusion D) =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) :=
  ((P.compatible_iff _ _).mp X.compatible).1

theorem covariance :
    letI := P.adjoint
    letI := X.coaction
    letI := TauCeti.Comodule.tensor ℂ A g X.V
    ∃ f : TauCeti.Comodule.Hom ℂ A (g ⊗[ℂ] X.V) X.V,
      f.toLinearMap = TensorProduct.lift X.action.toLinearMap :=
  ((P.compatible_iff _ _).mp X.compatible).2

/-- Form a module by the two actions on the same vector space. -/
abbrev ofCoefficients (W : ModuleCat.{u} ℂ) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (c : TauCeti.Comodule ℂ A W) (h : P.Compatible c σ) : Representations.{u} P :=
  ofActions h

@[simp] theorem coaction_ofCoefficients (W : ModuleCat.{u} ℂ)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (c : TauCeti.Comodule ℂ A W) (h : P.Compatible c σ) :
    (ofCoefficients (P := P) W σ c h).coaction = c :=
  R.action_injective (action_coaction (ofCoefficients (P := P) W σ c h))

@[instance_reducible] def ofCoaction (W : ModuleCat.{u} ℂ)
    (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W) (c : TauCeti.Comodule ℂ A W)
    (hd : letI := c
      ∀ D, σ (P.inclusion D) = TauCeti.Comodule.coactComponent (tangentFunctional A D))
    (hc : letI := P.adjoint
      letI := c
      letI := TauCeti.Comodule.tensor ℂ A g W
      ∃ f : TauCeti.Comodule.Hom ℂ A (g ⊗[ℂ] W) W,
        f.toLinearMap = TensorProduct.lift σ.toLinearMap) : Representations.{u} P :=
  ofCoefficients W σ c ((P.compatible_iff _ _).mpr ⟨hd, hc⟩)

@[simp] theorem coaction_ofCoaction (W : ModuleCat.{u} ℂ) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (c : TauCeti.Comodule ℂ A W) (hd hc) : (ofCoaction (P := P) W σ c hd hc).coaction = c :=
  coaction_ofCoefficients W σ c ((P.compatible_iff _ _).mpr ⟨hd, hc⟩)

abbrev IsHarishChandra : Prop := IsHarishChandraModule R.pair X.compactAction X.lieAction

theorem isHarishChandra_iff :
    X.IsHarishChandra ↔ IsFinitelyGeneratedLieAction X.action ∧
      FiniteTypeMultiplicities X.coaction := by
  have h := P.harishChandra_iff X.coaction X.action
  rw [and_iff_right X.compatible, and_comm] at h
  unfold GKCoordinates.HarishChandra at h
  rwa [action_coaction] at h

theorem admissible (h : X.IsHarishChandra) : FiniteTypeMultiplicities X.coaction :=
  (X.isHarishChandra_iff.mp h).2

theorem finite_compactHom (h : X.IsHarishChandra) (T : Type*) [AddCommGroup T]
    [Module ℂ T] [Module.Finite ℂ T] (d : TauCeti.Comodule ℂ A T) :
    letI := d
    letI := X.coaction
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A T X.V) :=
  RationalComodule.finite_hom_finite_source X.coaction (X.admissible h) T d

abbrev IsIrreducible : Prop := JointlySimple X.coaction X.action

theorem simple_iff :
    X.IsIrreducible ↔ IsSimpleModule (jointActionAlgebra X.compactAction X.lieAction) X.V := by
  have h := (R.simple_iff X.coaction X.action).symm
  rwa [action_coaction] at h

theorem isHC_iff_of_simple (hs : X.IsIrreducible) :
    X.IsHarishChandra ↔ FiniteTypeMultiplicities X.coaction := by
  rw [IsHarishChandra, isHarishChandraModule_iff_of_simple _ _ _ (X.simple_iff.mp hs),
    and_iff_right X.isGK, ← X.action_coaction, R.multiplicities_iff]

end Representations
end ClassicalFPP
