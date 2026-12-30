import SharedGK.Modules.Basic
import SharedGK.LieInduction.Stable
import SharedGK.LieInduction.InducedActions
import SharedGK.Modules.Structure
import SharedGK.Modules.CoactionMaps
import Mathlib.CategoryTheory.Abelian.Exact

/-! Induction for a stable subalgebra with the same compact group.
The adjunction is evaluation at the inducing generators in the balanced quotient. -/

noncomputable section
open CategoryTheory ClassicalFPP ClassicalFPP.ABPTV ClassicalFPP.RationalComodule
open Langlands.HarishChandra TauCeti.Comodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace Langlands.RealCoveringGroups.HarishChandraPair.Stable

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type} [Group K] {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {k : LieSubalgebra ℂ g} (h : H.Stable k)

theorem inclusion : k.incl.comp (coordinates h.pair).inclusion = (coordinates H).inclusion := rfl

theorem colinear :
    (k.incl.toLinearMap.rTensor H.group.Coord).comp (coordinates h.pair).adjoint.coact =
      (coordinates H).adjoint.coact.comp k.incl.toLinearMap := by
  apply colinear_of_separatingPoints H.group.point (separates H.group)
  intro t x
  change k.incl (action h.pair.group (coordinates h.pair).adjoint t x) =
    action H.group (coordinates H).adjoint t (k.incl x)
  rw [adjoint_action, adjoint_action]
  rfl


variable (Z : GK.{0} h.pair)
local notation "B" => H.group.Coord
local notation "P" => coordinates H
local notation "Q" => coordinates h.pair
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "iU" => (UniversalEnvelopingAlgebra.ι ℂ : g →ₗ⁅ℂ⁆ U)
local notation "jZ" => compactLieInducedGenerator k Z.lieAction
local notation "Rel" => compactLieInductionRelations k Z.lieAction

abbrev inducedCoaction : TauCeti.Comodule ℂ B (compactLieInducedModule k Z.lieAction) :=
  InducedActions.pairCoaction k Z.lieAction P Q Z.coaction Z.coaction_equations
    (canonicalPresentation H).preservesBracket h.colinear

/-- The balanced quotient of the enveloping algebra tensored with the inducing module.
The action of the group is induced by its diagonal action on the tensor product. -/
abbrev inducedSpace : GK.{0} H :=
  GK.ofCoaction (H := H) (h.inducedCoaction Z) (InducedActions.action k Z.lieAction)
    ⟨InducedActions.pair_differential k Z.lieAction P Q Z.coaction Z.coaction_equations
       (canonicalPresentation H).preservesBracket h.colinear h.inclusion
       (canonicalPresentation H).adjoint_differential,
     InducedActions.pair_covariance k Z.lieAction P Q Z.coaction Z.coaction_equations
       (canonicalPresentation H).preservesBracket h.colinear⟩

local notation "Ind" => h.inducedSpace Z

theorem induced_coaction : (Ind).coaction = h.inducedCoaction Z :=
  GK.coaction_ofCoaction _ _ _

private abbrev quotient : U ⊗[ℂ] Z.V →ₗ[ℂ] (Ind).V :=
  (Rel).mkQ.restrictScalars ℂ

private theorem generator_colinear :
    (jZ).rTensor B ∘ₗ Z.coact = (h.inducedCoaction Z).coact.comp jZ :=
  generator_rational k Z.lieAction (P).adjoint (canonicalPresentation H).preservesBracket (Q).adjoint Z.coaction h.colinear (InducedActions.inducing_covariance k Z.lieAction Q Z.coaction Z.coaction_equations)

private theorem quotient_tmul (u : U) (z : Z.V) :
    quotient h Z (u ⊗ₜ[ℂ] z) = u • jZ z := by
  change (Rel).mkQ (u ⊗ₜ[ℂ] z) = u • (Rel).mkQ ((1 : U) ⊗ₜ[ℂ] z)
  rw [← (Rel).mkQ.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]


/-- The equivariant generator sends a vector to its tensor with the unit. -/
def generator : Z ⟶ h.restrict.obj (Ind) := by
  refine GK.ofLinear (jZ) ?_ (fun x v ↦ (compactLieInducedGenerator_intertwines k Z.lieAction x v).symm)
  have e := (canonicalPresentation H).colinear_iff Z.coaction (h.inducedCoaction Z) (jZ)
  rw [GK.action_eq, GK.action_eq] at e
  have hz : action H.group Z.coaction = Z.compactAction := Z.coaction_action
  rw [hz] at e
  exact e.mp (h.generator_colinear Z)

variable (Y : GK.{0} H)

private theorem exists_lift (m : Z ⟶ h.restrict.obj Y) :
    ∃ F : Ind ⟶ Y, h.generator Z ≫ h.restrict.map F = m := by
  let f : Z.V →ₗ[ℂ] Y.V := GK.linear m
  have hLie (x : k) (v : Z.V) : f (Z.lieAction x v) = Y.lieAction (x : g) (f v) :=
    GK.lie m x v
  have hRat : f.rTensor B ∘ₗ Z.coact = Y.coact ∘ₗ f :=
    (GK.colinear (X := Z) (Y := h.restrict.obj Y) (GK.linear m)).mpr (GK.group m)
  let ρ := UniversalEnvelopingAlgebra.lift ℂ Y.lieAction
  let J : U ⊗[ℂ] Z.V →ₗ[ℂ] Y.V := (TensorProduct.lift ρ.toLinearMap).comp (TensorProduct.map LinearMap.id f)
  have hJ (u : U) (z : Z.V) : J (u ⊗ₜ[ℂ] z) = ρ u (f z) := rfl
  have hK : (Rel).restrictScalars ℂ ≤ LinearMap.ker J := by
    apply relations_le_ker_of_balanced
    intro u x z
    rw [hJ, hJ, map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply, hLie]
  let L : compactLieInducedModule k Z.lieAction →ₗ[ℂ] Y.V := ((Rel).restrictScalars ℂ).liftQ J hK
  have hcov : ∀ x v, Y.coact (Y.lieAction x v) = (TensorProduct.lift Y.lieAction.toLinearMap).rTensor B
      (tensorCombine ((P).adjoint.coact x ⊗ₜ[ℂ] Y.coact v)) := by
    let _ := (P).adjoint
    let _ := Y.coaction
    let _ := tensor ℂ B g Y.V
    obtain ⟨a, ha⟩ := Y.coaction_equations.2
    intro x v
    have he := (a.map_coact_apply (x ⊗ₜ[ℂ] v)).symm
    change Y.coact (a.toLinearMap (x ⊗ₜ[ℂ] v)) =
      a.toLinearMap.rTensor B (tensorCombine ((P).adjoint.coact x ⊗ₜ[ℂ] Y.coact v)) at he
    rwa [ha] at he
  have hRatL : L.rTensor B ∘ₗ (h.inducedCoaction Z).coact = Y.coact ∘ₗ L := by
    let _ := EnvelopingCoaction.comodule (P).adjoint (canonicalPresentation H).preservesBracket
    let _ := Z.coaction
    let _ := Y.coaction
    let _ : TauCeti.Comodule ℂ B (compactLieInducedModule k Z.lieAction) := h.inducedCoaction Z
    let _ := tensor ℂ B U Z.V
    let _ := tensor ℂ B U Y.V
    let q := quotientHom k Z.lieAction (P).adjoint (canonicalPresentation H).preservesBracket (Q).adjoint Z.coaction h.colinear (InducedActions.inducing_covariance k Z.lieAction Q Z.coaction Z.coaction_equations)
    let A : Hom ℂ B (U ⊗[ℂ] Y.V) Y.V :=
      ⟨TensorProduct.lift ρ.toLinearMap, EnvelopingCoaction.action_rational (P).adjoint (canonicalPresentation H).preservesBracket Y.coaction Y.lieAction hcov⟩
    let G := A.comp (Hom.tensorMap (Hom.id ℂ B U) (⟨f, hRat⟩ : Hom ℂ B Z.V Y.V))
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := (Rel).mkQ_surjective x
    change L.rTensor B (coact (C := B) (q w)) = Y.coact (L (q w))
    rw [← q.map_coact_apply]
    change L.rTensor B (q.toLinearMap.rTensor B (coact (C := B) w)) = _
    rw [← LinearMap.rTensor_comp_apply, show L.comp q.toLinearMap = G.toLinearMap from rfl]
    exact G.map_coact_apply w
  have hLieL : ∀ (x : g) (v : (Ind).V), L ((Ind).lieAction x v) = Y.lieAction x (L v) := by
    intro x y
    obtain ⟨w, rfl⟩ := (Rel).mkQ_surjective y
    change L (iU x • (Rel).mkQ w) = Y.lieAction x (L ((Rel).mkQ w))
    rw [← (Rel).mkQ.map_smul]
    change J (iU x • w) = Y.lieAction x (J w)
    induction w using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | tmul u z =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, hJ, hJ, map_mul, Module.End.mul_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]

  have hKext : ∀ t v, L ((Ind).compactAction t v) = Y.compactAction t (L v) := by
    apply (GK.colinear (X := Ind) (Y := Y) L).mp
    unfold GK.coact
    rw [h.induced_coaction]
    exact hRatL
  refine ⟨GK.ofLinear L hKext hLieL, GK.hom_ext (LinearMap.ext fun v ↦ ?_)⟩
  change J ((1 : U) ⊗ₜ[ℂ] v) = f v
  rw [hJ, map_one, Module.End.one_apply]

/-- A morphism out of algebraic induction is determined on the inducing vectors. -/
theorem pairInduced_hom_ext {F G : Ind ⟶ Y}
    (hfg : ∀ v, GK.linear F (jZ v) = GK.linear G (jZ v)) : F = G := by
  let ρ := UniversalEnvelopingAlgebra.lift ℂ Y.lieAction
  let LM (M : Ind ⟶ Y) : compactLieInducedModule k Z.lieAction →ₗ[ℂ] Y.V := GK.linear M
  have env (M : Ind ⟶ Y) (a : U) (x : compactLieInducedModule k Z.lieAction) :
      LM M (a • x) = ρ a (LM M x) := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x with
    | «ι» t =>
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact GK.lie M t x
    | algebraMap k =>
      rw [IsScalarTower.algebraMap_smul, ρ.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, map_smul]
    | add a b ha hb =>
      simp only [add_smul, map_add, LinearMap.add_apply, ha, hb]
    | mul a b ha hb =>
      rw [mul_smul, ha, hb, map_mul, Module.End.mul_apply]
  let q := quotient h Z
  have he : (GK.linear F).comp q = (GK.linear G).comp q := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, q, quotient_tmul]
    exact (env F u (jZ v)).trans ((congrArg (ρ u) (hfg v)).trans (env G u (jZ v)).symm)
  apply GK.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := (Rel).mkQ_surjective x
  exact LinearMap.congr_fun he w


/-- Frobenius reciprocity for the given actions. -/
def inductionHom : (Ind ⟶ Y) ≃ (Z ⟶ h.restrict.obj Y) where
  toFun F := h.generator Z ≫ h.restrict.map F
  invFun f := (h.exists_lift Z Y f).choose
  left_inv F := by
    let e := h.exists_lift Z Y (h.generator Z ≫ h.restrict.map F)
    apply h.pairInduced_hom_ext Z Y
    intro v
    exact LinearMap.congr_fun (congrArg (fun k : Z ⟶ h.restrict.obj Y ↦ GK.linear k) e.choose_spec) v
  right_inv f := (h.exists_lift Z Y f).choose_spec

private theorem postcompose (Z : GK.{0} h.pair) (X Y : GK.{0} H) (f : X ⟶ Y)
    (p : h.inducedSpace Z ⟶ X) :
    h.inductionHom Z Y (p ≫ f) = h.inductionHom Z X p ≫ h.restrict.map f :=
  GK.hom_ext rfl

def induce : GK.{0} h.pair ⥤ GK.{0} H :=
  Adjunction.leftAdjointOfEquiv h.inductionHom h.postcompose

def inductionAdjunction : h.induce ⊣ h.restrict :=
  Adjunction.adjunctionOfEquivLeft h.inductionHom h.postcompose

instance induction_additive : h.induce.Additive := h.inductionAdjunction.left_adjoint_additive

theorem exact_restriction : h.restrict.PreservesHomology := by
  let _ := h.inductionAdjunction.isRightAdjoint
  let _ := h.coinductionAdjunction.isLeftAdjoint
  exact h.restrict.preservesHomology_of_preservesEpis_and_kernels

end Langlands.RealCoveringGroups.HarishChandraPair.Stable
