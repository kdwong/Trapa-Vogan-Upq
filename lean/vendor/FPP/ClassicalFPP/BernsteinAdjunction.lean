import ClassicalFPP.CompletedRestrictionReciprocity
import ClassicalFPP.PairHeckeEquivariant
import ClassicalFPP.BernsteinFunctor
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "IndObj" => bernsteinGKModule D hD hDfin S hS hSfin r hP hQ
local notation "ResObj" => completedRestriction D hD hDfin S hS hSfin r hP hQ
local notation "IndMap" => bernsteinMap D hD hDfin S hS hSfin r hP hQ

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ

private def heckeHomEquiv {A I l : Type u} [CommRing A] [HopfAlgebra ℂ A] [DecidableEq I]
    [LieRing l] [LieAlgebra ℂ l]
    (T : I → TauCeti.Subcoalgebra ℂ A)
    (hT : DirectSum.IsInternal (fun i ↦ (T i).toSubmodule))
    (hTfin : ∀ i, FiniteDimensional ℂ (T i).toSubmodule)
    {J : GKCoordinates A l} [J.Presentation] (hJ : EnvelopingCoaction.PreservesBracket J.adjoint)
    (X Y : Representations.{u} J)
    (a : algebra T hT hTfin J hJ →ₙₐ[ℂ] Module.End ℂ X.V)
    (b : algebra T hT hTfin J hJ →ₙₐ[ℂ] Module.End ℂ Y.V)
    (ha : action T hT hTfin hJ X = a) (hb : action T hT hTfin hJ Y = b) :
    (X ⟶ Y) ≃ BalancedTensor.intertwiners a b where
  toFun f := ⟨Representations.linearMap f, by
    rw [← ha, ← hb]
    exact (action_intertwines_iff T hT hTfin hJ (X := X) (Y := Y) (Representations.linearMap f)).mpr
      (Representations.morphism_intertwines f)⟩
  invFun f := Representations.ofMap f.1 ((action_intertwines_iff T hT hTfin hJ (X := X) (Y := Y) f.1).mp
    (by intro k x; rw [ha, hb]; exact f.2 k x))
  left_inv _ := rfl
  right_inv _ := rfl

attribute [local irreducible] action bernsteinAction completedRestrictionAction

private theorem bernstein_recoveredAction (X : Representations.{u} Q) :
    action D hD hDfin hP (IndObj X) = bernsteinAction D hD hDfin S hS hSfin r hP hQ X :=
  recoverGKModule_action
    (V := bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X) D hD hDfin hP _
    (bernstein_localUnit D hD hDfin S hS hSfin r hP hQ X)

set_option maxHeartbeats 550000 in
/-- The adjunction bijection on maps of algebraic joint modules. -/
def bernsteinCompletedHomEquiv (X : Representations.{u} Q) (Y : Representations.{u} P) :
    (IndObj X ⟶ Y) ≃ (X ⟶ ResObj Y) := by
  let outward := heckeHomEquiv D hD hDfin hP (IndObj X) Y _ _
    (bernstein_recoveredAction D hD hDfin S hS hSfin r hP hQ X) rfl
  let inward := heckeHomEquiv S hS hSfin hQ X (ResObj Y) _ _ rfl
    (completedRestriction_pairAction D hD hDfin S hS hSfin r hP hQ Y)
  let curry := (bernsteinCompletedHeckeHomEquiv D hD hDfin S hS hSfin r hP hQ Y X).toEquiv
  exact outward.trans (curry.trans inward.symm)


local notation "adjHom" => bernsteinCompletedHomEquiv D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 650000 in
theorem bernsteinCompletedHomEquiv_apply (X : Representations.{u} Q) (Y : Representations.{u} P)
    (F : IndObj X ⟶ Y) (x : X.V) (k : ℋ) :
    (((Representations.linearMap (adjHom X Y F)) x).1).1 k =
      Representations.linearMap F (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x) := by
  let E := heckeHomEquiv D hD hDfin hP (IndObj X) Y _ _
    (bernstein_recoveredAction D hD hDfin S hS hSfin r hP hQ X) rfl
  exact bernsteinCompletedHeckeHomEquiv_apply D hD hDfin S hS hSfin r hP hQ Y X (E F) x k

attribute [local irreducible] bernsteinCompletedHomEquiv

private theorem bernsteinCompletedHomEquiv_natural (X' X : Representations.{u} Q) (Y : Representations.{u} P)
    (f : X' ⟶ X) (k : IndObj X ⟶ Y) :
    adjHom X' Y ((Ind).map f ≫ k) = f ≫ adjHom X Y k := by
  apply Representations.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  change ((Representations.linearMap (adjHom X' Y ((Ind).map f ≫ k)) x).1).1 a =
    ((Representations.linearMap (adjHom X Y k) (Representations.linearMap f x)).1).1 a
  have h₁ := bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ
    X' Y ((Ind).map f ≫ k) x a
  have h₂ := bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ
    X Y k (Representations.linearMap f x) a
  have h := bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ X'
    (Representations.linearMap f) (Representations.morphism_intertwines f) a x
  exact h₁.trans ((congrArg (Representations.linearMap k) h).trans h₂.symm)

/-- Completed restriction is a functor on algebraic joint modules. -/
def completedRestrictionFunctor : Representations.{u} P ⥤ Representations.{u} Q :=
  Adjunction.rightAdjointOfEquiv (F := Ind) (G_obj := ResObj) adjHom
    (bernsteinCompletedHomEquiv_natural D hD hDfin S hS hSfin r hP hQ)

/-- The algebraic Bernstein functor is left adjoint to completed restriction. -/
def bernsteinCompletedAdjunction : Ind ⊣ completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ :=
  Adjunction.adjunctionOfEquivRight (F := Ind) (G_obj := ResObj) adjHom
    (bernsteinCompletedHomEquiv_natural D hD hDfin S hS hSfin r hP hQ)

private theorem adjunctionOfEquivRight_homEquiv_eq
    {A B : Type*} [Category A] [Category B] {F : A ⥤ B} {G : B → A}
    (e : ∀ a b, (F.obj a ⟶ b) ≃ (a ⟶ G b))
    (he : ∀ a' a b f g, e a' b (F.map f ≫ g) = f ≫ e a b g) :
    (Adjunction.adjunctionOfEquivRight e he).homEquiv = e :=
  Adjunction.mkOfHomEquiv_homEquiv _

set_option maxHeartbeats 500000 in
theorem bernsteinCompletedAdjunction_homEquiv_apply (X : Representations.{u} Q) (Y : Representations.{u} P)
    (F : IndObj X ⟶ Y) (x : X.V) (k : ℋ) :
    (((Representations.linearMap ((bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ).homEquiv
      X Y F)) x).val).val k = Representations.linearMap F (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X k x) := by
  have h : (bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ).homEquiv = adjHom :=
    adjunctionOfEquivRight_homEquiv_eq (F := Ind) (G := ResObj) adjHom
      (bernsteinCompletedHomEquiv_natural D hD hDfin S hS hSfin r hP hQ)
  have he := congrArg (fun E ↦ (((Representations.linearMap (E X Y F)) x).val).val k) h
  exact he.trans (bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ X Y F x k)


/-- Completed restriction sends a regular-module homomorphism to its postcomposition
with the given pair homomorphism. -/
theorem completedRestrictionFunctor_map_apply {Y Y' : Representations.{u} P} (g : Y ⟶ Y')
    (x : (ResObj Y).V) (k : ℋ) :
    ((Representations.linearMap ((completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ).map g) x).val).val k =
      Representations.linearMap g (x.val.val k) := by
  let f := (adjHom (ResObj Y) Y).symm (𝟙 (ResObj Y))
  have h₁ := bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ (ResObj Y) Y f x k
  have h₂ := bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ (ResObj Y) Y' (f ≫ g) x k
  have hf : adjHom (ResObj Y) Y f = 𝟙 (ResObj Y) := (adjHom (ResObj Y) Y).apply_symm_apply _
  have hk : Representations.linearMap f (bernsteinTmul D hD hDfin S hS hSfin r hP hQ (ResObj Y) k x) =
      x.val.val k :=
    h₁.symm.trans (congrArg (fun a : ResObj Y ⟶ ResObj Y ↦ ((Representations.linearMap a x).val).val k) hf)
  exact h₂.trans (congrArg (Representations.linearMap g) hk)

end ClassicalFPP.PairHecke
