import SharedGK.Modules.Basic
import ClassicalFPP.ProductMultiplicityCoaction
import ClassicalFPP.PairTensor
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionAlgebra

noncomputable section

open WithConv Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An irreducible algebraic joint representation is finitely generated
by the Lie algebra. The span of the compact orbit of a nonzero vector is
finite dimensional, and its enveloping-algebra span is a joint submodule. -/
theorem Representations.finite_of_simple {C g : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [R : P.Presentation]
    (X : Representations P) (h : X.IsIrreducible) : IsFinitelyGeneratedLieAction X.action := by
  letI := X.simple_iff.mp h
  have he : jointActionModuleLieHom X.compactAction X.action X.V = X.action := by
    ext Y v
    rfl
  rw [← he]
  exact isFinitelyGeneratedLieAction_jointActionModuleLieHom_of_simple X.compactAction X.action
    (fun k Y ↦ ⟨R.pair.adjoint k Y, LinearMap.ext (X.isGK.2.1 k Y)⟩)
    (by rw [algebraActionRepresentation_jointActionCompactHom]; exact X.isGK.1.1)

variable {C g A V K : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [Ring A] [Algebra ℂ A] [Group K]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]
  {P : GKCoordinates C g} [R : P.Presentation] (X : Representations P)
  [Module A X.V] [IsScalarTower ℂ A X.V]
  (ε : K →* WithConv (C →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k => (ε k).ofConv)


set_option quotPrecheck false
local notation "ρ[" X "," ε "]" => (pointRepresentation (X).coaction).comp (ε)
local notation "𝔅[" X "," ε "]" => jointActionAlgebra ρ[X, ε] (X).action
local notation "κ[" X "," ε "]" => jointActionCompactHom ρ[X, ε] (X).action
local notation "η[" X "," ε "," T "]" => jointActionModuleLieHom ρ[X, ε] (X).action T

variable [hcomm : SMulCommClass A 𝔅[X, ε] X.V] (v : V) (hv : v ≠ 0)

include X ε hε v hv hcomm in
/-- The rational compact and Lie actions on the multiplicity factor in Corollary 10.2.
Both compatibility conditions are inherited through injective evaluation. -/
def multiplicityGK : Representations P := by
  classical
  let h := exists_moduleHom_rational_coaction (A := A) (B := 𝔅[X, ε]) (V := V) (M := X.V) X.coaction ε hε κ[X, ε]
    (fun _ _ => rfl) v hv
  let d := h.choose
  have hd := h.choose_spec
  let _ := X.coaction
  let _ := d
  let F : Hom ℂ C (V →ₗ[A] X.V) X.V :=
    ⟨(moduleHomEvaluation (A := A) (B := 𝔅[X, ε]) (M := X.V) v).restrictScalars ℂ, hd.1⟩
  refine Representations.ofCoaction (ModuleCat.of ℂ (V →ₗ[A] X.V)) η[X, ε, (V →ₗ[A] X.V)] d ?_ ?_
  · intro D
    apply LinearMap.ext
    intro f
    apply moduleHomEvaluation_injective (A := A) (B := 𝔅[X, ε]) (M := X.V) hv
    change X.action (P.inclusion D) (F f) =
      F (coactComponent (tangentFunctional C D) f)
    rw [X.differential D]
    exact differential_natural D F f
  · let _ := P.adjoint
    let _ := TauCeti.Comodule.tensor ℂ C g (V →ₗ[A] X.V)
    let T := TensorProduct.lift η[X, ε, (V →ₗ[A] X.V)].toLinearMap
    refine ⟨⟨T, colinear_of_separatingPoints (fun k => (ε k).ofConv) hε T ?_⟩, rfl⟩
    intro k t
    have ht : T.comp (atPoint (ε k).ofConv (TauCeti.Comodule.tensor ℂ C g (V →ₗ[A] X.V))) =
        (atPoint (ε k).ofConv d).comp T := by
      apply TensorProduct.ext'
      intro Y f
      change T (atPoint (ε k).ofConv (TauCeti.Comodule.tensor ℂ C g (V →ₗ[A] X.V))
        (Y ⊗ₜ[ℂ] f)) = atPoint (ε k).ofConv d (T (Y ⊗ₜ[ℂ] f))
      rw [atPoint_tensor (ε k).ofConv P.adjoint d]
      change η[X, ε, (V →ₗ[A] X.V)] (atPoint (ε k).ofConv P.adjoint Y) (atPoint (ε k).ofConv d f) =
        atPoint (ε k).ofConv d (η[X, ε, (V →ₗ[A] X.V)] Y f)
      rw [hd.2, hd.2]
      exact (jointActionModuleLieHom_covariant ρ[X, ε] X.action
        (fun k Y => atPoint (ε k).ofConv P.adjoint Y)
        (fun k Y x => X.atPoint_action (ε k).ofConv Y x) k Y f).symm
    exact LinearMap.congr_fun ht t

@[simp] theorem multiplicityGK_action (Y : g) (f : (V →ₗ[A] X.V)) :
    (multiplicityGK (A := A) (V := V) X ε hε v hv).action Y f = η[X, ε, (V →ₗ[A] X.V)] Y f := rfl

theorem multiplicityGK_coaction :
    (multiplicityGK (A := A) (V := V) X ε hε v hv).coaction =
      (exists_moduleHom_rational_coaction (A := A) (B := 𝔅[X, ε]) (V := V) (M := X.V)
        X.coaction ε hε κ[X, ε] (fun _ _ => rfl) v hv).choose :=
  R.action_injective (Representations.action_coaction
    (multiplicityGK (A := A) (V := V) X ε hε v hv))

theorem multiplicityGK_atPoint (k : K) (f : (V →ₗ[A] X.V)) :
    atPoint (ε k).ofConv (multiplicityGK (A := A) (V := V) X ε hε v hv).coaction f = κ[X, ε] k • f := by
  rw [multiplicityGK_coaction]
  exact (Classical.choose_spec (exists_moduleHom_rational_coaction (A := A) (B := 𝔅[X, ε]) (V := V) (M := X.V)
    X.coaction ε hε κ[X, ε] (fun _ _ => rfl) v hv)).2 k f

/-- Evaluation embeds the multiplicity factor as an algebraic joint module. -/
theorem multiplicityGK_evaluation :
    (multiplicityGK (A := A) (V := V) X ε hε v hv).Intertwines X
      ((moduleHomEvaluation (A := A) (B := 𝔅[X, ε]) (M := X.V) v).restrictScalars ℂ) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  unfold Representations.coact
  rw [multiplicityGK_coaction]
  exact (Classical.choose_spec (exists_moduleHom_rational_coaction (A := A) (B := 𝔅[X, ε]) (V := V) (M := X.V)
      X.coaction ε hε κ[X, ε] (fun _ _ => rfl) v hv)).1.symm

/-- Simplicity for the commuting joint action is irreducibility of the
inherited rational algebraic joint module. -/
theorem multiplicityGK_irreducible [IsSimpleModule 𝔅[X, ε] (V →ₗ[A] X.V)] :
    (multiplicityGK (A := A) (V := V) X ε hε v hv).IsIrreducible := by
  let Y := multiplicityGK (A := A) (V := V) X ε hε v hv
  let _ := Y.coaction
  let : Nontrivial (V →ₗ[A] X.V) := IsSimpleModule.nontrivial 𝔅[X, ε] (V →ₗ[A] X.V)
  constructor
  · change Nontrivial (V →ₗ[A] X.V)
    infer_instance
  · intro S hS
    have hs := (isSimpleModule_jointActionModule_iff ρ[X, ε] X.action
      (W := (V →ₗ[A] X.V))).mp (inferInstance : IsSimpleModule 𝔅[X, ε] (V →ₗ[A] X.V))
    have hK (k : K) (f : V →ₗ[A] X.V) (hf : f ∈ S) : κ[X, ε] k • f ∈ S := by
      rw [← multiplicityGK_atPoint (A := A) (V := V) X ε hε v hv k f]
      have hn := atPoint_natural (ε k).ofConv S.subtype.toLinearMap S.subtype.map_coact ⟨f, hf⟩
      change atPoint (ε k).ofConv Y.coaction f =
        (atPoint (ε k).ofConv S.instComodule (⟨f, hf⟩ : S)).val at hn
      rw [hn]
      exact (atPoint (ε k).ofConv S.instComodule (⟨f, hf⟩ : S)).property
    rcases hs S.toSubmodule hK (fun Z f hf => hS Z f hf) with hh | hh
    · left
      exact TauCeti.Subcomodule.ext fun f => by
        change f ∈ S.toSubmodule ↔ f ∈ (⊥ : Submodule ℂ (V →ₗ[A] X.V))
        rw [hh]
        rfl
    · right
      exact TauCeti.Subcomodule.ext fun f => by
        change f ∈ S.toSubmodule ↔ f ∈ (⊤ : Submodule ℂ (V →ₗ[A] X.V))
        rw [hh]
        rfl

theorem multiplicityGK_finitelyGenerated [IsSimpleModule 𝔅[X, ε] (V →ₗ[A] X.V)] :
    IsFinitelyGeneratedLieAction (multiplicityGK (A := A) (V := V) X ε hε v hv).action :=
  Representations.finite_of_simple _ (multiplicityGK_irreducible (A := A) (V := V) X ε hε v hv)

end ClassicalFPP
