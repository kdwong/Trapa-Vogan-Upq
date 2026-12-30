import Mathlib.CategoryTheory.Adjunction.Additive
import ClassicalFPP.ParabolicInflation
import ClassicalFPP.RationalInductionLift
import ClassicalFPP.PairProducts
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section Restriction

variable {B g h : Type u} [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)

/-- Restrict the Lie action while retaining the same compact group. -/
def restrictLieFunctor : Representations.{u} P ⥤ Representations.{u} Q where
  obj := inflate j hj ha
  map {X Y} f := ofMap (X := inflate j hj ha X) (Y := inflate j hj ha Y)
    (linearMap (X := X) (Y := Y) f)
    ⟨fun x v ↦ (morphism_intertwines f).1 (j x) v, by
      rw [inflate_coact, inflate_coact]
      exact (morphism_intertwines f).2⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

theorem restrictLieFunctor_coact (X : Representations.{u} P) :
    ((restrictLieFunctor j hj ha).obj X).coact = X.coact :=
  inflate_coact j hj ha X

theorem restrictLieFunctor_intertwines (X : Representations.{u} P) (Y : Representations.{u} Q)
    (f : X.V →ₗ[ℂ] Y.V) :
    ((restrictLieFunctor j hj ha).obj X).Intertwines Y f ↔
      IntertwinesRestriction j LinearMap.id X Y f := by
  unfold Intertwines IntertwinesRestriction
  rw [restrictLieFunctor_coact]
  rfl

instance : (restrictLieFunctor j hj ha).Additive where
  map_add := by intros; exact hom_ext rfl

instance : (restrictLieFunctor j hj ha).PreservesEpimorphisms where
  preserves f := epi_of_surjective _ (surjective_of_epi f)

/-- Lie restriction keeps the underlying linear map. Consequently an
isomorphism after restriction is already an isomorphism of pairs. -/
instance : (restrictLieFunctor j hj ha).ReflectsIsomorphisms where
  reflects f := by
    intro h
    letI := h
    have hinj : Function.Injective (linearMap f) :=
      injective_of_mono ((restrictLieFunctor j hj ha).map f)
    have hsurj : Function.Surjective (linearMap f) :=
      surjective_of_epi ((restrictLieFunctor j hj ha).map f)
    letI : Mono f := mono_of_injective f hinj
    letI : Epi f := epi_of_surjective f hsurj
    exact isIso_of_mono_of_epi f

end Restriction

end ClassicalFPP.Representations

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

private abbrev inducedObject (Z : Representations.{u} Q) : Representations.{u} P :=
  pairModule H P Q Z hP hi hinc hder

local notation "Ind" => inducedObject H P Q hP hi hinc hder
local notation "Res" => restrictLieFunctor H.incl hinc hi

private def generator (Z : Representations.{u} Q) : Z ⟶ (Res).obj (Ind Z) :=
  ofMap (compactLieInducedGenerator H Z.action) ⟨
    fun x v ↦ (compactLieInducedGenerator_intertwines H Z.action x v).symm,
    by
      rw [restrictLieFunctor_coact]
      unfold inducedObject Representations.coact
      rw [pairModule_coaction]
      exact (generator_rational H Z.action P.adjoint hP Q.adjoint Z.coaction hi
        (inducing_covariance H Q Z)).symm⟩

private theorem exists_lift (Z : Representations.{u} Q) (Y : Representations.{u} P)
    (f : Z ⟶ (Res).obj Y) : ∃ F : Ind Z ⟶ Y, generator H P Q hP hi hinc hder Z ≫
      (Res).map F = f := by
  have hf := morphism_intertwines f
  have hrat := hf.2
  rw [restrictLieFunctor_coact] at hrat
  obtain ⟨F, hF⟩ := exists_pairInducedLift H P Q Z hP hi hinc hder Y
    (linearMap f) hf.1 hrat.symm
  exact ⟨F, hom_ext (LinearMap.ext hF)⟩

/-- Frobenius reciprocity for algebraic induction at fixed compact group. -/
def lieInducedHomEquiv (Z : Representations.{u} Q) (Y : Representations.{u} P) :
    (Ind Z ⟶ Y) ≃ (Z ⟶ (Res).obj Y) where
  toFun F := generator H P Q hP hi hinc hder Z ≫ (Res).map F
  invFun f := (exists_lift H P Q hP hi hinc hder Z Y f).choose
  left_inv F := by
    let f := generator H P Q hP hi hinc hder Z ≫ (Res).map F
    let e := exists_lift H P Q hP hi hinc hder Z Y f
    apply pairInduced_hom_ext H P Q Z hP hi hinc hder Y
    intro v
    exact LinearMap.congr_fun (congrArg (fun k : Z ⟶ (Res).obj Y ↦ linearMap k) e.choose_spec) v
  right_inv f := (exists_lift H P Q hP hi hinc hder Z Y f).choose_spec

local notation "E" => lieInducedHomEquiv H P Q hP hi hinc hder
local notation "J" => generator H P Q hP hi hinc hder

private theorem lieInducedHomEquiv_postcomp {Z : Representations.{u} Q}
    {Y W : Representations.{u} P} (f : Ind Z ⟶ Y) (q : Y ⟶ W) :
    E Z W (f ≫ q) = E Z Y f ≫ (Res).map q := by
  change J Z ≫ (Res).map (f ≫ q) = (J Z ≫ (Res).map f) ≫ (Res).map q
  rw [Functor.map_comp, Category.assoc]

/-- Enveloping induction at fixed compact group is functorial. -/
def lieInductionFunctor : Representations.{u} Q ⥤ Representations.{u} P where
  obj := Ind
  map {Z W} f := (E Z (Ind W)).symm (f ≫ J W)
  map_id Z := (E Z (Ind Z)).injective (by
    rw [Equiv.apply_symm_apply]
    change 𝟙 Z ≫ J Z = J Z ≫ (Res).map (𝟙 (Ind Z))
    exact (Category.id_comp (J Z)).trans
      (((congrArg (fun k ↦ J Z ≫ k) ((Res).map_id (Ind Z))).trans
        (Category.comp_id (J Z))).symm))
  map_comp {X Y Z} f q := (E X (Ind Z)).injective (by
    rw [Equiv.apply_symm_apply, lieInducedHomEquiv_postcomp, Equiv.apply_symm_apply,
      Category.assoc, Category.assoc]
    exact congrArg (fun k : Y ⟶ (Res).obj (Ind Z) ↦ f ≫ k)
      ((E Y (Ind Z)).apply_symm_apply (q ≫ J Z)).symm)

@[simp] theorem lieInduction_map_generator {Z W : Representations.{u} Q}
    (f : Z ⟶ W) (v : Z.V) :
    linearMap ((lieInductionFunctor H P Q hP hi hinc hder).map f)
        (compactLieInducedGenerator H Z.action v) =
      compactLieInducedGenerator H W.action (linearMap f v) := by
  have he := (E Z (Ind W)).apply_symm_apply (f ≫ J W)
  exact LinearMap.congr_fun (congrArg (fun k : Z ⟶ (Res).obj (Ind W) ↦ linearMap k) he) v

/-- Enveloping induction is left adjoint to Lie restriction. -/
def lieInductionAdjunction :
    lieInductionFunctor H P Q hP hi hinc hder ⊣ Res :=
  Adjunction.mkOfHomEquiv
    { homEquiv := E
      homEquiv_naturality_right := lieInducedHomEquiv_postcomp H P Q hP hi hinc hder
      homEquiv_naturality_left_symm := by
        intro X Y Z f q
        apply (E X Z).injective
        change E X Z ((E X Z).symm (f ≫ q)) =
          E X Z ((E X (Ind Y)).symm (f ≫ J Y) ≫ (E Y Z).symm q)
        rw [Equiv.apply_symm_apply, lieInducedHomEquiv_postcomp, Equiv.apply_symm_apply,
          Category.assoc]
        exact congrArg (fun k : Y ⟶ (Res).obj Z ↦ f ≫ k) ((E Y Z).apply_symm_apply q).symm }

instance : (lieInductionFunctor H P Q hP hi hinc hder).Additive :=
  (lieInductionAdjunction H P Q hP hi hinc hder).left_adjoint_additive

include hP hder in
/-- Restriction of the Lie action at fixed compact group is exact. -/
theorem restrictLie_preservesHomology : (Res).PreservesHomology := by
  let _ : (Res).IsRightAdjoint := (lieInductionAdjunction H P Q hP hi hinc hder).isRightAdjoint
  exact (Res).preservesHomology_of_preservesEpis_and_kernels

end ClassicalFPP.RationalInduction
