import Upq.Aq.PowerModule
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.RelativePairCoefficients

/-! # The ordinary Zuckerman counit on upper invariants -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {M : GKCoordinates B g} [M.Presentation]
open Representations LieCochain
namespace SplitPair
variable (S : SplitPair P M) {X Y Z I : Representations.{0} M}

section
variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
local notation "Γ" => zuckermanFunctor (Q := M) hP S.res.coordinate.toCoalgHom.toLinearMap
local notation "A" => restrictCompactZuckermanAdjunction S.res hP
local notation "R" => restrictCompactFunctor S.res

local notation "res₀" => S.res.coordinate.toCoalgHom.toLinearMap

abbrev counit (X : Representations.{0} M) : ((Γ).obj X).V →ₗ[ℂ] X.V :=
  X.zuckermanCounit.{0,0} (P := P) hP (res₀)

theorem counit_injective (X : Representations.{0} M) :
    Function.Injective (S.counit hP X) := by
  let U := (Γ).obj X
  let L := S.counit hP X
  let T := S.p.stable U (LinearMap.ker L) (by
    intro x v h
    have hu : L (U.action x v) = X.action x (L v) :=
      (morphism_intertwines ((A).counit.app X)).1 _ _
    rw [LinearMap.mem_ker,hu,show L v = 0 from h,map_zero])
  have hz := (isZuckerman_zuckermanModule.{0,0} (P := P) X hP (res₀)).map_ext
    T.inclusion_intertwines (intertwines_zero T.asGK U)
    (LinearMap.ext fun t ↦ (show L t.val = 0 from t.property).trans (map_zero L).symm)
  exact (injective_iff_map_eq_zero _).mpr fun v hv ↦ LinearMap.congr_fun hz ⟨v,hv⟩

abbrev fixed (X : Representations.{0} M) : Submodule ℂ X.V :=
  actionInvariantSubmodule (S.top X).action.toLinearMap

def mapFixed (f : S.top X ⟶ S.top Y) : S.fixed X →ₗ[ℂ] S.fixed Y :=
  let l := linearMap f
  let F : X.V →ₗ[ℂ] Y.V := l
  F.restrict (by
    intro v hv
    refine (mem_actionInvariantSubmodule _ _).mpr fun x ↦ ?_
    have hx : X.action (S.a.lie x) v = 0 := (mem_actionInvariantSubmodule _ _).mp hv x
    exact ((morphism_intertwines f).1 x v).symm.trans
      ((congrArg F hx).trans (map_zero _)))

def algebraicFixed (X : Representations.{0} M) : (S.lower X).StableSubmodule :=
  S.p.stable (S.lower X) (S.fixed X) fun x v hv ↦
    (S.mapFixed (X := X) (Y := X) (S.lowerAction X x) ⟨v,hv⟩).property

def into (X : Representations.{0} M) : (R).obj (S.algebraicFixed X).asGK ⟶ X :=
  ofMap (S.algebraicFixed X).inclusion (by
    apply S.m.intertwines
    intro x v
    change ↥(S.fixed X) at v
    change X.action (S.b.lie x) v.val = X.action x v.val
    have he : X.action (S.a.lie x) v.val = 0 := (mem_actionInvariantSubmodule _ _).mp v.property x
    conv => rhs; rw [← S.add x,map_add,LinearMap.add_apply,he,zero_add])

theorem fixed_lift (X : Representations.{0} M) (v : X.V)
    (hv : ∀ x, X.action (S.a.lie x) v = 0) :
    ∃ w : ((Γ).obj X).V, (∀ x, ((Γ).obj X).action (S.a.lie x) w = 0) ∧
      S.counit hP X w = v := by
  let T := S.algebraicFixed X
  let t : T.asGK.V := ⟨v,(mem_actionInvariantSubmodule _ _).mpr hv⟩
  obtain ⟨f,⟨hf,he⟩,_⟩ := (isZuckerman_zuckermanModule.{0,0} (P := P) X hP (res₀)).2
    T.asGK (linearMap (S.into X)) ((restrictCompact_intertwines_iff S.res _ _ _).mp
      (morphism_intertwines (S.into X)))
  refine ⟨f t,fun x ↦ ?_,LinearMap.congr_fun he t⟩
  have hz : T.asGK.action (S.a.lie x) t = 0 := by
    apply Subtype.ext
    change X.action (S.b.lie (S.a.lie x)) v = 0
    rw [S.ba,map_zero,LinearMap.zero_apply]
  exact (hf.1 _ _).symm.trans ((congrArg f hz).trans (map_zero _))

/-! ## The augmented term of the upper resolution -/

local notation "𝟙₀" => relativePairTrivial M

def onOne (X : Representations.{0} M) : (𝟙₀ ⟶ S.top X) →ₗ[ℂ] S.fixed X where
  toFun f := ⟨linearMap f (ULift.up (1 : ℂ)), (mem_actionInvariantSubmodule _ _).mpr fun x ↦ by
    have he := (morphism_intertwines f).1 x (ULift.up (1 : ℂ))
    change linearMap f 0 = X.action (S.a.lie x) _ at he
    exact he.symm.trans (map_zero _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fromFixed (v : S.fixed X) : 𝟙₀ ⟶ S.top X :=
  ofMap ((LinearMap.toSpanSingleton ℂ X.V v.val).comp ULift.moduleEquiv.toLinearMap)
    (by
      apply S.m.intertwines
      intro x c
      change (0 : ℂ) • v.val = X.action (S.a.lie x) (c.down • v.val)
      rw [zero_smul,map_smul,show X.action (S.a.lie x) v.val = 0 from (mem_actionInvariantSubmodule _ _).mp v.property x,smul_zero])

def fixedEquiv (X : Representations.{0} M) : (𝟙₀ ⟶ S.top X) ≃ₗ[ℂ] S.fixed X where
  toLinearMap := S.onOne X
  invFun := S.fromFixed
  left_inv f := by
    refine hom_ext (LinearMap.ext fun v ↦ ?_)
    have hv : v.down • (ULift.up (1 : ℂ) : (𝟙₀).V) = v := ULift.ext _ _ (mul_one _)
    exact (map_smul (linearMap f) v.down (ULift.up (1 : ℂ))).symm.trans (congrArg _ hv)
  right_inv v := Subtype.ext (one_smul ℂ v.val)

/-! ## Restriction of the ordinary counit to upper invariants -/

abbrev inv (Z : Representations.{0} P) : Submodule ℂ Z.V := S.fixed ((R).obj Z)

def restrictCounit {Z : Representations.{0} P} (X : Representations.{0} M) (e : Z ≅ (Γ).obj X) :
    S.inv Z ≃ₗ[ℂ] S.fixed X := by
  let π := (R).map e.hom ≫ (A).counit.app X
  refine LinearEquiv.ofBijective (S.mapFixed (S.topHom π)) ⟨?_,?_⟩
  · intro u v huv
    exact Subtype.ext (injective_of_mono e.hom (S.counit_injective hP X (congrArg Subtype.val huv)))
  · intro v
    obtain ⟨w,hw,he⟩ := S.fixed_lift hP X v.val ((mem_actionInvariantSubmodule _ _).mp v.property)
    refine ⟨S.mapFixed (S.topHom ((R).map e.inv)) ⟨w,(mem_actionInvariantSubmodule _ _).mpr hw⟩,Subtype.ext ?_⟩
    exact (congrArg (S.counit hP X)
      (LinearMap.congr_fun (congrArg linearMap e.inv_hom_id) w)).trans he
end

end SplitPair
end Upq.Aq

end
