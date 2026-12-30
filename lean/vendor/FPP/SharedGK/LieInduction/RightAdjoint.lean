import SharedGK.Modules.Basic
import SharedGK.LieInduction.Cofree
import SharedGK.Modules.Restriction
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Additive

/-! The right adjoint to restriction along a homomorphism of the two actions. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K L g h : Type} [Group K] [Group L]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {H : HarishChandraPair K g} {J : HarishChandraPair L h}
  (a : L →* K) (b : h →ₗ⁅ℂ⁆ g)
  (c : ∀ X : GK.{u} H, IsGKModule J (X.compactAction.comp a) (X.lieAction.comp b))

/-- The coefficients at the generators must agree with the actions of the smaller pair. -/
def restrictionRelations (Z : GK.{u} J) :
    Submodule ℂ (FreeMonoid (K ⊕ g) → Z.V) where
  carrier := { f |
    (∀ l, f (FreeMonoid.of (.inl (a l))) = Z.compactAction l (f 1)) ∧
    (∀ Y, f (FreeMonoid.of (.inr (b Y))) = Z.lieAction Y (f 1)) }
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    rintro f k ⟨hf, hf'⟩ ⟨hk, hk'⟩
    exact ⟨fun l ↦ (congrArg₂ (· + ·) (hf l) (hk l)).trans (map_add _ _ _).symm,
      fun Y ↦ (congrArg₂ (· + ·) (hf' Y) (hk' Y)).trans (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro r f ⟨hf,hf'⟩
    exact ⟨fun l ↦ (congrArg (r • ·) (hf l)).trans (map_smul _ _ _).symm,
      fun Y ↦ (congrArg (r • ·) (hf' Y)).trans (map_smul _ _ _).symm⟩

/-- The algebraic part of the space of equivariant functions on words. -/
abbrev relativeFunctions (H : HarishChandraPair K g) (Z : GK.{u} J) : GK.{u} H :=
  solutions H (restrictionRelations a b Z)

local notation "R" => pullback a b c
local notation "D" Z:arg => restrictionRelations a b Z

def emptyCoefficient (Z : GK.{u} J) : (R).obj (relativeFunctions a b H Z) ⟶ Z :=
  ofLinear (evaluate H (D Z))
    (fun l v ↦ (evaluate_translate H (D Z) v (FreeMonoid.of (.inl (a l)))).trans
      ((solution_mem H (D Z) v).1 l))
    (fun Y v ↦ (evaluate_translate H (D Z) v (FreeMonoid.of (.inr (b Y)))).trans
      ((solution_mem H (D Z) v).2 Y))

def transpose {X : GK.{u} H} {Z : GK.{u} J} (f : (R).obj X ⟶ Z) :
    X ⟶ relativeFunctions a b H Z :=
  extend (D Z) (X := X) (linear f) (fun v ↦ by
    let q : X.V →ₗ[ℂ] Z.V := linear f
    have e : coefficients (X := X) q v 1 = q v :=
      congrArg q (DFunLike.congr_fun (map_one X.obj.ρ) v)
    exact ⟨fun l ↦ (group f l v).trans (congrArg (Z.compactAction l) e.symm),
      fun Y ↦ (lie f Y v).trans (congrArg (Z.lieAction Y) e.symm)⟩)

theorem transpose_evaluate {X : GK.{u} H} {Z : GK.{u} J} (f : (R).obj X ⟶ Z) (v : X.V) :
    evaluate H (D Z) (linear (transpose a b c f) v) = linear f v :=
  congrArg (fun x : X.V ↦ linear f x) (DFunLike.congr_fun (map_one X.obj.ρ) v)

/-- Frobenius reciprocity. Its inverse evaluates at the empty word. -/
def restrictionHom (X : GK.{u} H) (Z : GK.{u} J) :
    ((R).obj X ⟶ Z) ≃ (X ⟶ relativeFunctions a b H Z) where
  toFun := transpose a b c
  invFun f := (R).map f ≫ emptyCoefficient a b c Z
  left_inv f := hom_ext (LinearMap.ext fun v ↦ transpose_evaluate a b c f v)
  right_inv f := solutions_hom_ext (D Z) (fun v ↦
    transpose_evaluate a b c ((R).map f ≫ emptyCoefficient a b c Z) v)

theorem restrictionHom_natural (X Y : GK.{u} H) (Z : GK.{u} J)
    (f : X ⟶ Y) (k : (R).obj Y ⟶ Z) :
    restrictionHom a b c X Z ((R).map f ≫ k) = f ≫ restrictionHom a b c Y Z k := by
  apply solutions_hom_ext (D Z)
  intro v
  exact (transpose_evaluate a b c ((R).map f ≫ k) v).trans
    (transpose_evaluate a b c k (linear f v)).symm

def rightRestrictionAdjoint : GK.{u} J ⥤ GK.{u} H :=
  Adjunction.rightAdjointOfEquiv (restrictionHom a b c) (restrictionHom_natural a b c)

def restrictionAdjunction : (R) ⊣ rightRestrictionAdjoint a b c :=
  Adjunction.adjunctionOfEquivRight (restrictionHom a b c) (restrictionHom_natural a b c)

end Langlands.HarishChandra.GK
