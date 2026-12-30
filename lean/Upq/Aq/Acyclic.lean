import Upq.Aq.PowerModule

/-! # The lower action on morphisms into the upper restriction -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} {M : GKCoordinates B g} [R : M.Presentation]
open Representations
namespace SplitPair
variable (S : SplitPair P M) {X Y Z I : Representations.{0} M}

def TopOnly (X : Representations.{0} M) := ∀ x v, X.action (S.b.lie x) v = 0

def FiniteGenerators (X : Representations.{0} M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (v : ι → X.V), ∀ (Y : Representations.{0} M) (f g : X ⟶ Y),
    (∀ i, linearMap f (v i) = linearMap g (v i)) → f = g

def cycles (f : X ⟶ Y) (I : Representations.{0} M) : Submodule ℂ (Y ⟶ S.top I) :=
  LinearMap.ker (Linear.leftComp ℂ (S.top I) f)

def act (f : X ⟶ Y) (I : Representations.{0} M) (x : g) (v : S.cycles f I) : S.cycles f I :=
  ⟨v.val ≫ S.lowerAction I x,by
    change f ≫ v.val ≫ S.lowerAction I x = 0
    rw [← Category.assoc,show f ≫ v.val = 0 from v.property,Limits.zero_comp]⟩

def evaluate {ι : Type} (f : X ⟶ Y) (I : Representations.{0} M) (v : ι → Y.V) :
    S.cycles f I →ₗ[ℂ] (ι → I.V) where
  toFun w i := linearMap w.val (v i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lower_module [P.Presentation] (f : X ⟶ Y) (I : Representations.{0} M) (hY : FiniteGenerators Y) :
    ∃ T : Representations.{0} M, ∃ E : T.V ≃ₗ[ℂ] S.cycles f I, ∀ x t,
      E (T.action x t) = S.act f I x (E t) := by
  obtain ⟨ι,hi,v,hv⟩ := hY
  apply S.m.by_evaluation (S.bot I) (S.evaluate f I v) _ _ (fun x t i ↦ rfl)
  intro a b e
  exact Subtype.ext (hv _ _ _ (congrFun e))

section
/-! ## The evaluation of all cocycles as one equivariant morphism -/

variable (f : X ⟶ Y) {T : Representations.{0} M} (E : T.V ≃ₗ[ℂ] S.cycles f I)
    (hE : ∀ x t, E (T.action x t) = S.act f I x (E t))

def values : T.V →ₗ[ℂ] (Y.V →ₗ[ℂ] I.V) :=
  let F := forgetLinear (P := M)
  let h := F.mapLinearMap ℂ (X := Y) (Y := S.top I)
  (ModuleCat.homLinearEquiv (S := ℂ)).toLinearMap.comp
    (h.comp ((S.cycles f I).subtype.comp E.toLinearMap))

include hE in
theorem values_action (x : g) (y : Y.V) (t : T.V) :
    S.values f E (T.action x t) y = I.action (S.b.lie x) (S.values f E t y) := by
  change linearMap (E (T.action x t)).val y = _
  rw [hE]
  rfl

include hE in
theorem zero_upper (x : g) (t : T.V) : T.action (S.a.lie x) t = 0 := by
  apply E.injective
  rw [map_zero,hE]
  refine Subtype.ext (hom_ext ?_)
  change (I.action (S.b.lie (S.a.lie x))).comp (S.values f E t) = 0
  rw [S.ba,map_zero,LinearMap.zero_comp]

def ev : Y.V ⊗[ℂ] T.V →ₗ[ℂ] I.V := TensorProduct.lift (S.values f E).flip

theorem ev_apply (y : Y.V) (t : T.V) :
    S.ev f E (y ⊗ₜ[ℂ] t) = S.values f E t y := rfl

include hE in
theorem ev_intertwines : (tensorProduct Y T R.separates).Intertwines I (S.ev f E) := by
  apply S.m.intertwines
  intro x
  suffices (S.ev f E).comp ((tensorProduct Y T R.separates).action x) =
      (I.action x).comp (S.ev f E) from LinearMap.congr_fun this
  refine TensorProduct.ext' fun y t ↦ ?_
  have hu : S.values f E t (Y.action x y) = I.action (S.a.lie x) (S.values f E t y) :=
    (morphism_intertwines (E t).val).1 _ _
  change S.ev f E ((tensorProduct Y T R.separates).action x (y ⊗ₜ[ℂ] t)) = I.action x (S.ev f E (y ⊗ₜ[ℂ] t))
  rw [tensorProduct_action_tmul,map_add,
    S.ev_apply,S.ev_apply,S.ev_apply,S.values_action f E hE,hu,← LinearMap.add_apply,← map_add,S.add]

def universal : tensorProduct Y T R.separates ⟶ I := ofMap (S.ev f E) (S.ev_intertwines f E hE)

theorem killed : (tensorRight T R.separates).map f ≫ S.universal f E hE = 0 := by
  refine hom_ext (TensorProduct.ext' fun x t ↦ ?_)
  have hz : f ≫ (E t).val = 0 := (E t).property
  exact LinearMap.congr_fun (congrArg linearMap hz) x
end

/-! ## Acyclicity of the upper complex for an injective coefficient module -/

theorem acyclic [P.Presentation] (D : ShortComplex (Representations.{0} M)) (hD : D.Exact)
    (I : Representations.{0} M) [Injective I] (hy : FiniteGenerators D.X₂) (hz : S.TopOnly D.X₃)
    (f : D.X₂ ⟶ S.top I) (hf : D.f ≫ f = 0) :
    ∃ g : D.X₃ ⟶ S.top I, D.g ≫ g = f := by
  obtain ⟨T,E,hE⟩ := S.lower_module D.f I hy
  obtain ⟨t,ht⟩ := E.surjective ⟨f,hf⟩
  let F := tensorRight T R.separates
  have he := hD.map F
  let u := he.descToInjective (S.universal D.f E hE) (S.killed D.f E hE)
  let L : D.X₃.V →ₗ[ℂ] I.V :=
    (linearMap u).comp ((TensorProduct.mk ℂ D.X₃.V T.V).flip t)
  have hl : D.X₃.Intertwines (S.top I) L := by
    apply S.m.intertwines
    intro x y
    have hu := (morphism_intertwines u).1 (S.a.lie x) (y ⊗ₜ[ℂ] t)
    change linearMap u ((tensorProduct D.X₃ T R.separates).action _ (y ⊗ₜ[ℂ] t)) = _ at hu
    have hx : D.X₃.action (S.a.lie x) y = D.X₃.action x y := by
      conv => rhs; rw [← S.add x,map_add,LinearMap.add_apply,hz,add_zero]
    rw [tensorProduct_action_tmul,LieHom.id_apply,hx,S.zero_upper D.f E hE,TensorProduct.tmul_zero,add_zero] at hu
    exact hu
  refine ⟨ofMap L hl,hom_ext (LinearMap.ext fun y ↦ ?_)⟩
  have hc := he.comp_descToInjective (S.universal D.f E hE) (S.killed D.f E hE)
  have hd := LinearMap.congr_fun (congrArg linearMap hc) (y ⊗ₜ[ℂ] t)
  change linearMap u (linearMap D.g y ⊗ₜ[ℂ] t) = linearMap (E t).val y at hd
  rw [ht] at hd
  exact hd

instance : S.upperRestriction.Additive where
  map_add := hom_ext rfl

theorem upper_exact (D : ShortComplex (Representations.{0} M)) (hD : D.Exact) :
    (D.map S.upperRestriction).Exact :=
  (shortComplex_exact_iff_range _).mpr ((shortComplex_exact_iff_range D).mp hD)

end SplitPair
end Upq.Aq

end
