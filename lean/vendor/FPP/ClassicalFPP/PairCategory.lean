import ClassicalFPP.ZuckermanComplex
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace ClassicalFPP.Representations

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

theorem intertwines_id (X : Representations.{u} P) : X.Intertwines X LinearMap.id := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

open Langlands.HarishChandra

abbrev linearMap {X Y : Representations.{u} P} (f : X ⟶ Y) : X.V →ₗ[ℂ] Y.V := GK.linear f

theorem colinear_iff (X Y : Representations.{u} P) (f : X.V →ₗ[ℂ] Y.V) :
    f.rTensor A ∘ₗ X.coact = Y.coact ∘ₗ f ↔
    ∀ k v, f (X.compactAction k v) = Y.compactAction k (f v) := by
  have h := R.colinear_iff X.coaction Y.coaction f
  rwa [action_coaction, action_coaction] at h

abbrev ofMap {X Y : Representations.{u} P} (f : X.V →ₗ[ℂ] Y.V)
    (hf : X.Intertwines Y f) : X ⟶ Y :=
  GK.ofLinear f ((colinear_iff X Y f).mp hf.2.symm) hf.1

theorem morphism_intertwines {X Y : Representations.{u} P} (f : X ⟶ Y) :
    X.Intertwines Y (linearMap f) :=
  ⟨GK.lie f, ((colinear_iff X Y _).mpr (GK.group f)).symm⟩

@[ext] theorem hom_ext {X Y : Representations.{u} P} {f h : X ⟶ Y}
    (e : linearMap f = linearMap h) : f = h := GK.hom_ext e

@[simp] theorem linearMap_id (X : Representations.{u} P) : linearMap (𝟙 X : X ⟶ X) = LinearMap.id := rfl

@[simp] theorem linearMap_comp {X Y Z : Representations.{u} P} (f : X ⟶ Y) (h : Y ⟶ Z) :
    linearMap (f ≫ h) = (linearMap h).comp (linearMap f) := rfl

@[simp] theorem linearMap_smul {X Y : Representations.{u} P} (r : ℂ) (f : X ⟶ Y) :
    linearMap (r • f) = r • linearMap f := rfl

@[simp] theorem linearMap_zero (X Y : Representations.{u} P) :
    linearMap (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem linearMap_add {X Y : Representations.{u} P} (f h : X ⟶ Y) :
    linearMap (f + h) = (linearMap f) + (linearMap h) := rfl

abbrev forgetLinear : Representations.{u} P ⥤ ModuleCat.{u} ℂ := GK.underlying R.pair

/-- Equivariance can be tested after an equivariant injective linear map. -/
theorem intertwines_of_injective_comp {X Y Z : Representations.{u} P} {i : Y.V →ₗ[ℂ] Z.V}
    {f : X.V →ₗ[ℂ] Y.V} (hi : Y.Intertwines Z i) (hinj : Function.Injective i)
    (hf : X.Intertwines Z (i.comp f)) : X.Intertwines Y f := by
  refine ⟨fun a v ↦ hinj ((hf.1 a v).trans (hi.1 a (f v)).symm), ?_⟩
  apply LinearMap.ext
  intro v
  apply Module.Flat.rTensor_preserves_injective_linearMap i hinj
  have h₁ : Z.coact (i (f v)) = i.rTensor A (Y.coact (f v)) := LinearMap.congr_fun hi.2 (f v)
  have h₂ : Z.coact (i (f v)) = (i.comp f).rTensor A (X.coact v) := LinearMap.congr_fun hf.2 v
  change i.rTensor A (Y.coact (f v)) = i.rTensor A (f.rTensor A (X.coact v))
  rw [← h₁, h₂, LinearMap.rTensor_comp_apply]

/-- Equivariance can be tested after an equivariant surjective linear map. -/
theorem intertwines_of_comp_surjective {X Y Z : Representations.{u} P} {p : X.V →ₗ[ℂ] Y.V}
    {f : Y.V →ₗ[ℂ] Z.V} (hp : X.Intertwines Y p) (hsurj : Function.Surjective p)
    (hf : X.Intertwines Z (f.comp p)) : Y.Intertwines Z f := by
  constructor
  · intro a w
    obtain ⟨v, rfl⟩ := hsurj w
    change f (Y.action a (p v)) = Z.action a (f (p v))
    rw [← hp.1 a v]
    exact hf.1 a v
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hsurj w
    have h₁ : Y.coact (p v) = p.rTensor A (X.coact v) := LinearMap.congr_fun hp.2 v
    have h₂ : Z.coact (f (p v)) = (f.comp p).rTensor A (X.coact v) := LinearMap.congr_fun hf.2 v
    change Z.coact (f (p v)) = f.rTensor A (Y.coact (p v))
    rw [h₁, h₂, LinearMap.rTensor_comp_apply]

/-- A bijective intertwiner is an isomorphism of joint modules. -/
def isoOfBijective {X Y : Representations.{u} P} (f : X ⟶ Y)
    (hf : Function.Bijective (linearMap f)) : X ≅ Y := by
  let E := LinearEquiv.ofBijective (linearMap f) hf
  have hE : E.symm.toLinearMap.comp (linearMap f) = LinearMap.id :=
    LinearMap.ext E.symm_apply_apply
  have hE' : (linearMap f).comp E.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext E.apply_symm_apply
  refine ⟨f, ofMap E.symm.toLinearMap ?_, hom_ext hE, hom_ext hE'⟩
  exact intertwines_of_comp_surjective (morphism_intertwines f) hf.2 (hE ▸ intertwines_id X)

/-- An equivariant linear equivalence induces an isomorphism of joint modules. -/
def isoOfLinearEquiv {X Y : Representations.{u} P} (f : X.V ≃ₗ[ℂ] Y.V)
    (hf : X.Intertwines Y f.toLinearMap) : X ≅ Y :=
  isoOfBijective (ofMap f.toLinearMap hf) f.bijective

end ClassicalFPP.Representations
