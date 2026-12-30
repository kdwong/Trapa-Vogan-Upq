import LanglandsLean.RepresentationTheory.HarishChandra.Modules.BaseChangeBracket
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieRegularity
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SmoothFiniteCoinduction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinite
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.RingTheory.Finiteness.Lattice
import LieGroups.HomomorphismDifferential
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Differentiation of induced right translations

The home entry is `unitary_shimura.differentiated_induction`. Differentiate
the original right translates of smooth equivariant functions.
-/

noncomputable section

open Function Manifold
open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

variable {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate the right-translation action at the identity, on a function
with values in a real normed space.

Blueprint: unitary_shimura.differentiated_induction
-/
def rightTranslationDerivative (X : GroupLieAlgebra I G) (f : G → V) : G → V :=
  fun g ↦ mvfderiv I (fun t ↦ f (g * t)) (1 : G) X

variable {I} {f : G → V}

omit [LieGroup I ∞ G] in
/-- A chain-rule description using the left-invariant field of the
infinitesimal right translation.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem rightTranslationDerivative_eq_invariantField [ContMDiffMul I ∞ G]
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (X : GroupLieAlgebra I G) (g : G) :
    rightTranslationDerivative I X f g = mvfderiv I f g (mulInvariantVectorField X g) := by
  exact mfderiv_comp_apply_of_eq (1 : G)
    (hf.mdifferentiableAt (x := g) (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiableAt (by simp))
    (mul_one g) X

/-- Differentiated right translation preserves smoothness.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem contMDiff_rightTranslationDerivative
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (X : GroupLieAlgebra I G) :
    ContMDiff I 𝓘(ℝ, V) ∞ (rightTranslationDerivative I X f) := by
  have h := (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp
    (contMDiff_mulInvariantVectorField_infty X)
  exact h.congr (fun g ↦ rightTranslationDerivative_eq_invariantField hf X g)

private theorem rightTranslationDerivative_clm (L : V →L[ℝ] V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (X : GroupLieAlgebra I G) (g : G) :
    rightTranslationDerivative I X (L ∘ f) g = L (rightTranslationDerivative I X f g) := by
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ (fun t ↦ f (g * t)) := hf.comp contMDiff_mul_left
  have hd := mfderiv_comp_apply (1 : G) (L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
    (hs.mdifferentiableAt (by simp)) X
  rw [L.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
  exact hd

/-- Differentiated right translation preserves the left equivariance in the
given induced function space.

Blueprint: unitary_shimura.bounded_induction
-/
theorem rightTranslationDerivative_mem_coindV_of_continuous
    {B : Type*} [Monoid B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    (φ : B →* G) (σ : Representation ℂ B V)
    (hσ : ∀ b, Continuous (σ b))
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (he : f ∈ Representation.coindV φ σ)
    (X : GroupLieAlgebra I G) :
    rightTranslationDerivative I X f ∈ Representation.coindV φ σ := by
  rw [Representation.mem_coindV] at he ⊢
  intro b g
  let L : V →L[ℝ] V := ⟨(σ b).restrictScalars ℝ, hσ b⟩
  have eq : (fun t ↦ f (φ b * t)) = L ∘ f := funext (he b)
  have d := rightTranslationDerivative_clm L hf X g
  rw [← eq] at d
  simp only [rightTranslationDerivative, mul_assoc] at d ⊢
  exact d

/-- Differentiated right translation preserves the left equivariance in the
given induced function space.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem rightTranslationDerivative_mem_coindV
    {B : Type*} [Monoid B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (φ : B →* G) (σ : Representation ℂ B V)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (he : f ∈ Representation.coindV φ σ)
    (X : GroupLieAlgebra I G) :
    rightTranslationDerivative I X f ∈ Representation.coindV φ σ :=
  rightTranslationDerivative_mem_coindV_of_continuous φ σ (fun b ↦ (σ b).continuous_of_finiteDimensional) hf he X

/-- Right translation transports the infinitesimal action by the adjoint map.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem rightTranslationDerivative_covariant
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (k : G) (X : GroupLieAlgebra I G) (g : G) :
    rightTranslationDerivative I X f (g * k) =
      rightTranslationDerivative I (LieGroups.lieAdjoint (I := I) k X)
        (fun x ↦ f (x * k)) g := by
  let c : G → G := MulAut.conj k
  let F : G → V := fun t ↦ f ((g * t) * k)
  have hcomp : (fun t ↦ f ((g * k) * t)) = F ∘ c := by
    funext t
    have he : (g * k) * t = (g * c t) * k := by
      dsimp [c, MulAut.conj_apply]
      group
    exact congrArg f he
  have hF : ContMDiff I 𝓘(ℝ, V) ∞ F :=
    hf.comp (contMDiff_mul_right.comp contMDiff_mul_left)
  have hc : ContMDiff I I ∞ c := LieGroups.contMDiff_conjugation k
  unfold rightTranslationDerivative
  rw [hcomp]
  exact mfderiv_comp_apply_of_eq (1 : G)
    (hF.mdifferentiableAt (x := (1 : G)) (by simp))
    (hc.mdifferentiableAt (by simp)) (by simp [c]) X

section CompactFinite

variable {B K : Type*} [Monoid B] [Monoid K]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  (φ : B →* G) (σ : Representation ℂ B V)

private def smoothInducedSubmodule : Submodule ℂ (Representation.coindV φ σ) where
  carrier := {f | ContMDiff I 𝓘(ℝ, V) ∞ f.val}
  zero_mem' := contMDiff_const
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' c _ hf := ((c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ).contMDiff.comp hf

variable (hσ : ∀ b, Continuous (σ b))

set_option backward.isDefEq.respectTransparency false in
private def derivativeOnSmoothSubmodule
    (S : Submodule ℂ (Representation.coindV φ σ))
    (hS : S ≤ smoothInducedSubmodule (I := I) φ σ) :
    GroupLieAlgebra I G →ₗ[ℝ] S →ₗ[ℂ] Representation.coindV φ σ where
  toFun X :=
    { toFun := fun f ↦ ⟨rightTranslationDerivative I X f.val.val,
        rightTranslationDerivative_mem_coindV_of_continuous φ σ hσ (hS f.property) f.val.property X⟩
      map_add' := fun f g ↦ by
        apply Subtype.ext
        funext x
        have hf : ContMDiff I 𝓘(ℝ, V) ∞ (fun t ↦ f.val.val (x * t)) :=
          (hS f.property : ContMDiff I 𝓘(ℝ, V) ∞ f.val.val).comp contMDiff_mul_left
        have hg : ContMDiff I 𝓘(ℝ, V) ∞ (fun t ↦ g.val.val (x * t)) :=
          (hS g.property : ContMDiff I 𝓘(ℝ, V) ∞ g.val.val).comp contMDiff_mul_left
        change mvfderiv I ((fun t ↦ f.val.val (x * t)) + fun t ↦ g.val.val (x * t))
          (1 : G) X = _
        rw [mvfderiv_add (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
        rfl
      map_smul' := fun c f ↦ by
        apply Subtype.ext
        funext g
        exact rightTranslationDerivative_clm ((c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) (hS f.property) X g }
  map_add' X Y := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact map_add (mvfderiv I (fun t ↦ f.val.val (g * t)) (1 : G)) X Y
  map_smul' r X := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    exact map_smul (mvfderiv I (fun t ↦ f.val.val (g * t)) (1 : G)) r X

set_option backward.isDefEq.respectTransparency false in
/-- Differentiated right translation preserves compact finiteness on smooth
induced functions for finite-dimensional ambient Lie algebra.

Blueprint: unitary_shimura.bounded_induction
-/
theorem rightTranslationDerivative_mem_kFiniteVectors_of_continuous [FiniteDimensional ℝ E]
    (i : K →* G) (f : Representation.coindV φ σ)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f.val)
    (hfin : f ∈ kFiniteVectors ((Representation.coind φ σ).comp i))
    (X : GroupLieAlgebra I G) :
    (⟨rightTranslationDerivative I X f.val,
        rightTranslationDerivative_mem_coindV_of_continuous φ σ hσ hf f.property X⟩ :
      Representation.coindV φ σ) ∈ kFiniteVectors ((Representation.coind φ σ).comp i) := by
  classical
  obtain ⟨S, hfS, hS⟩ := hfin
  let W := S.toSubmodule ⊓ smoothInducedSubmodule (I := I) φ σ
  have hWS : W ≤ S.toSubmodule := inf_le_left
  have hWsm : W ≤ smoothInducedSubmodule (I := I) φ σ := inf_le_right
  let : AddCommGroup S.toSubmodule := Submodule.addCommGroup
    (R := ℂ) (M := Representation.coindV φ σ) S.toSubmodule
  let : Module.Finite ℂ S.toSubmodule := hS
  let e : (↥W) →ₗ[ℂ] (↥S.toSubmodule) := Submodule.inclusion hWS
  let : Module.Finite ℂ W := Module.Finite.of_injective e (Submodule.inclusion_injective hWS)
  let : Module.Finite ℝ (GroupLieAlgebra I G) := (inferInstance : Module.Finite ℝ E)
  let b := Module.finBasis ℝ (GroupLieAlgebra I G)
  let D := derivativeOnSmoothSubmodule φ σ hσ W hWsm
  let U := ⨆ j, (D (b j)).range
  have hU (Y : GroupLieAlgebra I G) (w : W) : D Y w ∈ U := by
    have hrep := congrArg (fun Z ↦ D Z w) (b.sum_repr Y)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hrep
    rw [← hrep]
    exact Submodule.sum_mem _ fun j _ ↦
      U.smul_of_tower_mem (b.repr Y j) (le_iSup (fun l ↦ (D (b l)).range) j ⟨w, rfl⟩)
  apply (mem_kFiniteVectors_iff _ _).mpr
  refine ⟨U, ?_, fun k ↦ ?_⟩
  · let _ (j : Fin (Module.finrank ℝ (GroupLieAlgebra I G))) :=
      Module.Finite.range (D (b j))
    dsimp only [U]
    infer_instance
  · let fk : W := ⟨((Representation.coind φ σ).comp i) k f,
      S.apply_mem_toSubmodule k hfS, hf.comp contMDiff_mul_right⟩
    have eq : ((Representation.coind φ σ).comp i) k (D X ⟨f,hfS,hf⟩) =
        D (LieGroups.lieAdjoint (I := I) (i k) X) fk :=
      Subtype.ext (funext (rightTranslationDerivative_covariant hf (i k) X))
    exact eq.symm ▸ hU (LieGroups.lieAdjoint (I := I) (i k) X) fk

variable [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- Differentiated right translation preserves compact finiteness on smooth
induced functions for finite-dimensional ambient Lie algebra.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem rightTranslationDerivative_mem_kFiniteVectors [FiniteDimensional ℝ E]
    (i : K →* G) (f : Representation.coindV φ σ)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f.val)
    (hfin : f ∈ kFiniteVectors ((Representation.coind φ σ).comp i))
    (X : GroupLieAlgebra I G) :
    (⟨rightTranslationDerivative I X f.val,
        rightTranslationDerivative_mem_coindV φ σ hf f.property X⟩ :
      Representation.coindV φ σ) ∈ kFiniteVectors ((Representation.coind φ σ).comp i) :=
  rightTranslationDerivative_mem_kFiniteVectors_of_continuous φ σ
    (fun b ↦ (σ b).continuous_of_finiteDimensional) i f hf hfin X

end CompactFinite
section Bracket

variable [CompleteSpace E]

/-- The commutator of differentiated right translations is differentiation
in the Lie bracket direction.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem rightTranslationDerivative_lie
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (X Y : GroupLieAlgebra I G) (g : G) :
    rightTranslationDerivative I ⁅X, Y⁆ f g =
      rightTranslationDerivative I X (rightTranslationDerivative I Y f) g -
        rightTranslationDerivative I Y (rightTranslationDerivative I X f) g := by
  rw [rightTranslationDerivative_eq_invariantField hf,
    rightTranslationDerivative_eq_invariantField (contMDiff_rightTranslationDerivative hf Y),
    rightTranslationDerivative_eq_invariantField (contMDiff_rightTranslationDerivative hf X),
    GroupLieAlgebra.bracket_def, mulInvariantVector_mlieBracket]
  have he (Z : GroupLieAlgebra I G) : rightTranslationDerivative I Z f =
      fun x ↦ mvfderiv I f x (mulInvariantVectorField Z x) :=
    funext (rightTranslationDerivative_eq_invariantField hf Z)
  rw [he X, he Y]
  exact mvfderiv_mlieBracket hf.contMDiffAt ENat.LEInfty.minSmoothness_le_infty
    (mdifferentiableAt_mulInvariantVectorField X) (mdifferentiableAt_mulInvariantVectorField Y)

end Bracket

section ComplexAction

variable {B K : Type*} [Monoid B] [Monoid K]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  (i : K →* G) (φ : B →* G) (σ : Representation ℂ B V)
  (hσ : ∀ b, Continuous (σ b))

local notation "Induced" => Subrepresentation.toSubmodule
  (smoothFiniteCoinducedSubrepresentation I i φ σ)

local instance differentiatedActionAddCommGroup : AddCommGroup Induced :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) Induced

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private def inducedRealDifferential :
    GroupLieAlgebra I G →ₗ[ℝ] Module.End ℂ Induced := by
  let D := derivativeOnSmoothSubmodule φ σ hσ Induced (fun _ h ↦ h.1)
  have hmem (X : GroupLieAlgebra I G) (f : Induced) : D X f ∈ Induced := by
    exact ⟨contMDiff_rightTranslationDerivative f.property.1 X,
      rightTranslationDerivative_mem_kFiniteVectors_of_continuous φ σ hσ i f.val f.property.1 f.property.2 X⟩
  exact {
    toFun := fun X ↦ (D X).codRestrict Induced (hmem X)
    map_add' := fun X Y ↦ LinearMap.ext fun f ↦
      Subtype.ext (DFunLike.congr_fun (D.map_add X Y) f)
    map_smul' := fun r X ↦ LinearMap.ext fun f ↦
      Subtype.ext (DFunLike.congr_fun (D.map_smul r X) f) }

set_option backward.isDefEq.respectTransparency false in
private theorem inducedRealDifferential_lie (X Y : GroupLieAlgebra I G) :
    inducedRealDifferential i φ σ hσ ⁅X, Y⁆ =
      ⁅inducedRealDifferential i φ σ hσ X, inducedRealDifferential i φ σ hσ Y⁆ := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact rightTranslationDerivative_lie f.property.1 X Y g

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complexified differentiated right-translation action on the
smooth compact-finite induced functions.

Blueprint: unitary_shimura.bounded_induction
-/
def differentiatedInducedActionOfContinuous :
    (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ Induced where
  toLinearMap := (inducedRealDifferential i φ σ hσ).liftBaseChange ℂ
  map_lie' {X Y} := Langlands.HarishChandra.liftBaseChange_map_lie
    (A := ℂ) (R := ℝ) (M := Module.End ℂ Induced) (L := GroupLieAlgebra I G)
    (inducedRealDifferential i φ σ hσ) (inducedRealDifferential_lie i φ σ hσ) X Y

/-- The complex Lie action on a pure tensor is the corresponding scalar
multiple of the differential of right translation.

Blueprint: unitary_shimura.bounded_induction
-/
theorem differentiatedInducedActionOfContinuous_tmul_apply (z : ℂ) (X : GroupLieAlgebra I G)
    (f : Induced) (g : G) :
    ((differentiatedInducedActionOfContinuous i φ σ hσ (z ⊗ₜ[ℝ] X) f).val.val) g =
      z • rightTranslationDerivative I X f.val.val g := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Right translation intertwines the complexified differentiated action
with the complexification of the adjoint action.

Blueprint: unitary_shimura.bounded_induction
-/
theorem differentiatedInducedActionOfContinuous_covariant
    (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : Induced) :
    let ρ := (smoothFiniteCoinducedSubrepresentation I i φ σ).toRepresentation
    ρ k (differentiatedInducedActionOfContinuous i φ σ hσ X f) =
      differentiatedInducedActionOfContinuous i φ σ hσ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (LieGroups.lieAdjoint (I := I) (i k)).toLinearMap X) (ρ k f) := by
  dsimp only
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul z X =>
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change (differentiatedInducedActionOfContinuous i φ σ hσ (z ⊗ₜ[ℝ] X) f).val.val (g * i k) =
      (differentiatedInducedActionOfContinuous i φ σ hσ (z ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) (i k) X)
        ((smoothFiniteCoinducedSubrepresentation I i φ σ).toRepresentation k f)).val.val g
    rw [differentiatedInducedActionOfContinuous_tmul_apply, differentiatedInducedActionOfContinuous_tmul_apply]
    exact congrArg (z • ·) (rightTranslationDerivative_covariant f.property.1 (i k) X g)
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

variable [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- The complexified differentiated right-translation action on the
smooth compact-finite induced functions.

Blueprint: unitary_shimura.differentiated_induction
-/
def differentiatedInducedAction :
    (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ Induced :=
  differentiatedInducedActionOfContinuous i φ σ (fun b ↦ (σ b).continuous_of_finiteDimensional)

/-- The complex Lie action on a pure tensor is the corresponding scalar
multiple of the differential of right translation.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem differentiatedInducedAction_tmul_apply (z : ℂ) (X : GroupLieAlgebra I G)
    (f : Induced) (g : G) :
    ((differentiatedInducedAction i φ σ (z ⊗ₜ[ℝ] X) f).val.val) g =
      z • rightTranslationDerivative I X f.val.val g := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Right translation intertwines the complexified differentiated action
with the complexification of the adjoint action.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem differentiatedInducedAction_covariant
    (k : K) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : Induced) :
    let ρ := (smoothFiniteCoinducedSubrepresentation I i φ σ).toRepresentation
    ρ k (differentiatedInducedAction i φ σ X f) =
      differentiatedInducedAction i φ σ (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        (LieGroups.lieAdjoint (I := I) (i k)).toLinearMap X) (ρ k f) :=
  differentiatedInducedActionOfContinuous_covariant i φ σ
    (fun b ↦ (σ b).continuous_of_finiteDimensional) k X f

end ComplexAction

section CompactDifferential

variable {EK HK K B : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [Monoid B]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  (i : K →* G) (φ : B →* G) (σ : Representation ℂ B V)
  (hσ : ∀ b, Continuous (σ b))

local notation "F" => smoothFiniteCoinducedSubrepresentation I i φ σ
local notation "W" => Subrepresentation.toSubmodule (F)

local instance : AddCommGroup W :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV φ σ) W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- An intertwiner from a finite-dimensional smooth compact representation
carries the compact orbit differential to the induced Lie action.

Blueprint: unitary_shimura.bounded_induction
-/
theorem differentiatedInducedActionOfContinuous_intertwiningMap_finiteOrbitDerivative
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (hi : ContMDiff IK I ∞ i)
    (τ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hsm : IsSmoothFiniteRepresentation (I := IK) hU τ)
    (j : τ.IntertwiningMap (F).toRepresentation) (v : U) (X : GroupLieAlgebra IK K) :
    j (finiteOrbitDerivative (I := IK) hU τ v X) =
      differentiatedInducedActionOfContinuous i φ σ hσ (1 ⊗ₜ[ℝ] (mfderiv IK I i 1 X)) (j v) := by
  let := hU
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [differentiatedInducedActionOfContinuous_tmul_apply, one_smul]
  let N := Fin (Module.finrank ℂ U) → ℂ
  let e : U ≃ₗ[ℂ] N := (Module.finBasis ℂ U).equivFun
  let J : U →ₗ[ℂ] V :=
    (LinearMap.proj g).comp ((Representation.coindV φ σ).subtype.comp
      ((W).subtype.comp j.toLinearMap))
  let L : N →L[ℝ] V := ((J.comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  let u : K → N := fun k ↦ e (τ k v)
  let q : G → V := fun h ↦ (j v).val.val (g * h)
  have hq : ContMDiff I 𝓘(ℝ, V) ∞ q := (j v).property.1.comp contMDiff_mul_left
  have hu : ContMDiff IK 𝓘(ℝ, N) ∞ u :=
    ((isSmoothFiniteRepresentation_iff_contMDiff hU τ e).mp hsm) v
  have hfun : (L : N → V) ∘ u = q ∘ (i : K → G) := by
    funext k
    change J (e.symm (e (τ k v))) = _
    rw [e.symm_apply_apply]
    change (j (τ k v)).val.val g = _
    rw [j.isIntertwining]
    rfl
  have hv := finiteOrbitDerivative_map (I := IK) hU τ e hsm v X
  have hL := mfderiv_comp_apply (I := IK) (I' := 𝓘(ℝ, N)) (I'' := 𝓘(ℝ, V))
    (g := (L : N → V)) (f := u) (1 : K) (L.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hu.mdifferentiableAt (by simp)) X
  have hiq := mfderiv_comp_apply_of_eq (I := IK) (I' := I) (I'' := 𝓘(ℝ, V)) (1 : K)
    (hq.mdifferentiableAt (x := 1) (by simp)) (hi.mdifferentiableAt (x := 1) (by simp)) i.map_one X
  change J (finiteOrbitDerivative (I := IK) hU τ v X) =
    mfderiv I 𝓘(ℝ, V) q 1 (mfderiv IK I i 1 X)
  calc
    _ = L (e (finiteOrbitDerivative (I := IK) hU τ v X)) :=
      (congrArg J (e.symm_apply_apply _)).symm
    _ = L (mfderiv IK 𝓘(ℝ, N) u 1 X) := congrArg L hv
    _ = (show V from mfderiv 𝓘(ℝ, N) 𝓘(ℝ, V) L (u 1) (mfderiv IK 𝓘(ℝ, N) u 1 X)) :=
      congrArg (fun T : N →L[ℝ] V ↦ T (mfderiv IK 𝓘(ℝ, N) u 1 X)) L.mfderiv_eq.symm
    _ = (show V from mfderiv IK 𝓘(ℝ, V) (L ∘ u) 1 X) := hL.symm
    _ = (show V from mfderiv IK 𝓘(ℝ, V) (q ∘ i) 1 X) :=
      @congrArg (K → V) V _ _ (fun a ↦ mfderiv IK 𝓘(ℝ, V) a 1 X) hfun
    _ = _ := hiq

/-- On each smooth finite-dimensional invariant subspace, the compact
orbit differential agrees with the induced Lie action along the inclusion.

Blueprint: unitary_shimura.bounded_induction
-/
theorem differentiatedInducedActionOfContinuous_eq_finiteOrbitDerivative
    (hi : ContMDiff IK I ∞ i)
    (S : Subrepresentation (F).toRepresentation) (hS : Module.Finite ℂ S.toSubmodule)
    (hsm : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation)
    (v : S.toSubmodule) (X : GroupLieAlgebra IK K) :
    S.toSubmodule.subtype (finiteOrbitDerivative (I := IK) hS S.toRepresentation v X) =
      differentiatedInducedActionOfContinuous i φ σ hσ (1 ⊗ₜ[ℝ] (mfderiv IK I i 1 X)) v.val :=
  differentiatedInducedActionOfContinuous_intertwiningMap_finiteOrbitDerivative i φ σ hσ hi
    S.toRepresentation hS hsm ⟨S.toSubmodule.subtype, fun k ↦ by ext w; rfl⟩ v X

variable [Module.Finite ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- An intertwiner from a finite-dimensional smooth compact representation
carries the compact orbit differential to the induced Lie action.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
    (hi : ContMDiff IK I ∞ i)
    (τ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hsm : IsSmoothFiniteRepresentation (I := IK) hU τ)
    (j : τ.IntertwiningMap (F).toRepresentation) (v : U) (X : GroupLieAlgebra IK K) :
    j (finiteOrbitDerivative (I := IK) hU τ v X) =
      differentiatedInducedAction i φ σ (1 ⊗ₜ[ℝ] (mfderiv IK I i 1 X)) (j v) :=
  differentiatedInducedActionOfContinuous_intertwiningMap_finiteOrbitDerivative i φ σ
    (fun b ↦ (σ b).continuous_of_finiteDimensional) hi τ hU hsm j v X

/-- On each smooth finite-dimensional invariant subspace, the compact
orbit differential agrees with the induced Lie action along the inclusion.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem differentiatedInducedAction_eq_finiteOrbitDerivative
    (hi : ContMDiff IK I ∞ i)
    (S : Subrepresentation (F).toRepresentation) (hS : Module.Finite ℂ S.toSubmodule)
    (hsm : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation)
    (v : S.toSubmodule) (X : GroupLieAlgebra IK K) :
    S.toSubmodule.subtype (finiteOrbitDerivative (I := IK) hS S.toRepresentation v X) =
      differentiatedInducedAction i φ σ (1 ⊗ₜ[ℝ] (mfderiv IK I i 1 X)) v.val :=
  differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative i φ σ hi
    S.toRepresentation hS hsm ⟨S.toSubmodule.subtype, fun k ↦ by ext w; rfl⟩ v X

end CompactDifferential

end Langlands.RealCoveringGroups
