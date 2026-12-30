import ClassicalFPP.CompactFiniteHom
import ClassicalFPP.LieRestrictionTensorEvaluation
import ClassicalFPP.PairTensorHomFunctor

noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups

namespace ClassicalFPP.Representations
universe u
variable {B k g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing k] [LieAlgebra ℂ k] [LieRing g] [LieAlgebra ℂ g]
  {Pk : GKCoordinates B k} [Pk.Presentation] {P : GKCoordinates B g} [P.Presentation]
  (hfull : Function.Surjective Pk.inclusion)
  (j : k →ₗ⁅ℂ⁆ g) (hj : j.comp Pk.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Pk.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (T : Representations.{u} Pk)

local notation "Res" => restrictLieFunctor j hj ha
local notation "U" => Functor.obj (Res) (adjointModule P hP hder)
local notation "F" => tensorRight (U) hB

/-- Ambient Lie evaluation is a complex linear natural transformation on
compact multiplicity spaces. -/
def compactHomAdjointAction :
    (Res) ⋙ (linearCoyoneda ℂ _).obj (Opposite.op T) ⟶
      (Res) ⋙ (linearCoyoneda ℂ _).obj (Opposite.op ((F).obj T)) where
  app Z := ModuleCat.ofHom
    { toFun := compactHom_adjointAction hfull j hj ha hP hder hB
      map_add' f h := by
        apply hom_ext
        refine TensorProduct.ext' (fun (v : T.V) (x : g) ↦ ?_)
        change Z.action x (linearMap f v + linearMap h v) =
          Z.action x (linearMap f v) + Z.action x (linearMap h v)
        exact (Z.action x).map_add _ _
      map_smul' c f := by
        apply hom_ext
        refine TensorProduct.ext' (fun (v : T.V) (x : g) ↦ ?_)
        change Z.action x (c • linearMap f v) = c • Z.action x (linearMap f v)
        exact (Z.action x).map_smul c _ }
  naturality {Z W} a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply hom_ext
    refine TensorProduct.ext' (fun (v : T.V) (x : g) ↦ ?_)
    change W.action x (linearMap a (linearMap f v)) =
      linearMap a (Z.action x (linearMap f v))
    exact ((morphism_intertwines a).1 x (linearMap f v)).symm

@[simp] theorem compactHomAdjointAction_app
    (Z : Representations.{u} P) (f : T ⟶ (Res).obj Z) :
    (compactHomAdjointAction hfull j hj ha hP hder hB T).app Z f =
      compactHom_adjointAction hfull j hj ha hP hder hB f := rfl

set_option backward.isDefEq.respectTransparency false in
omit T in
/-- A natural compact comparison that preserves evaluation of the ambient
action on finite compact types lifts to a natural comparison of joint modules. -/
theorem exists_ambientNatIso_of_compactHom_adjointAction
    {C : Type*} [Category C] {F' G' : C ⥤ Representations.{u} P}
    (e : F' ⋙ (Res) ≅ G' ⋙ (Res))
    (he : ∀ (X : C) (V : Representations.{u} Pk)
      [FiniteDimensional ℂ V.V] (f : V ⟶ (Res).obj (F'.obj X)),
      compactHom_adjointAction hfull j hj ha hP hder hB f ≫ e.hom.app X =
        compactHom_adjointAction hfull j hj ha hP hder hB (f ≫ e.hom.app X)) :
    ∃ E : F' ≅ G', ∀ X, (Res).map (E.hom.app X) = e.hom.app X := by
  have h (X : C) : ∃ E : F'.obj X ≅ G'.obj X, (Res).map E.hom = e.hom.app X :=
    exists_ambientIso_of_compactHom_adjointAction hfull j hj ha hP hder hB (e.app X) (he X)
  choose E hE using h
  refine ⟨NatIso.ofComponents E (fun {X Y} f ↦ ?_), hE⟩
  have hXY : (Res).map (F'.map f ≫ (E Y).hom) =
      (Res).map ((E X).hom ≫ G'.map f) := by
    rw [Functor.map_comp, Functor.map_comp, hE X, hE Y]
    exact e.hom.naturality f
  exact hom_ext (congrArg (fun a : (Res).obj (F'.obj X) ⟶ (Res).obj (G'.obj Y) ↦ linearMap a) hXY)

section Transposition

variable [FiniteDimensional ℂ g]

local notation "A" => adjointModule P hP hder
local instance compactAdjointAmbientFinite : FiniteDimensional ℂ (A).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local instance compactAdjointRestrictedFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local notation "μ" => adjointActionCurried P hP hder hB
local notation "e" => restrictLieTensorDualIso j hj ha hB (A)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a compact multiplicity space, transposing Lie evaluation is
postcomposition by the restricted transpose of the ambient Lie action. -/
theorem compactHomAdjointAction_transpose
    (Z : Representations.{u} P) (f : T ⟶ (Res).obj Z) :
    (tensorRightHomIso hB T (U)).hom.app ((Res).obj Z)
      (compactHom_adjointAction hfull j hj ha hP hder hB f) =
    f ≫ (Res).map ((μ).app Z) ≫ (e).hom.app Z := by
  let Y := (Res).obj Z
  let a := compactHom_adjointAction hfull j hj ha hP hder hB f
  rw [tensorRightHomIso_hom_app]
  apply hom_ext
  apply LinearMap.ext
  intro t
  apply (tensorDualEval hB (U) Y).injective
  apply LinearMap.ext
  intro x
  let b := linearMap f t
  change tensorDualEval hB (U) Y
      (linearMap ((tensorDualAdjunction hB (U)).homEquiv T Y a) t) x =
    tensorDualEval hB (U) Y (linearMap ((e).hom.app Z) (linearMap ((μ).app Z) b)) x
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  change tensorDualEval hB (U) Y
      (linearMap (tensorDualHomLinearEquiv hB (U) T Y a) t) x =
    tensorDualEval hB (U) Y (linearMap ((e).hom.app Z) (linearMap ((μ).app Z) b)) x
  rw [tensorDualHomLinearEquiv_apply_eval, restrictLieTensorDualIso_hom_apply j hj ha hB (A) Z]
  change linearMap a (t ⊗ₜ[ℂ] x) = tensorDualEval hB (A) Z (linearMap ((μ).app Z) b) x
  exact (compactHom_adjointAction_apply hfull j hj ha hP hder hB f t x).trans
    (transposeTensorEvaluation_apply hB (A) (adjointActionNatTrans P hP hder hB) Z b x).symm

set_option maxHeartbeats 1450000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact comparison with the transported transpose of the ambient action
also transports the untransposed action on every compact multiplicity space. -/
theorem compactHomAdjointAction_transport
    (Z : Representations.{u} P) (W V : Representations.{u} Pk)
    (a : (Res).obj Z ⟶ W)
    (p : (tensorRight (finiteDualModule hB (U)) hB).obj W ≅ V) (d : W ⟶ V)
    (h : (Res).map ((μ).app Z) ≫ (e).hom.app Z ≫
      (tensorRight (finiteDualModule hB (U)) hB).map a ≫ p.hom = a ≫ d)
    (f : T ⟶ (Res).obj Z) :
    compactHom_adjointAction hfull j hj ha hP hder hB f ≫ a =
      (tensorRightHomIso hB T (U)).inv.app W (f ≫ a ≫ d ≫ p.inv) := by
  let q := tensorRightHomIso hB T (U)
  let G := tensorRight (finiteDualModule hB (U)) hB
  let z := compactHom_adjointAction hfull j hj ha hP hder hB f
  have ht : (q.hom.app W).hom (z ≫ a) =
      (q.hom.app ((Res).obj Z)).hom z ≫ G.map a := by
    rw [tensorRightHomIso_hom_app, tensorRightHomIso_hom_app]
    exact (tensorDualAdjunction hB (U)).homEquiv_naturality_right z a
  have ht₀ : (q.hom.app ((Res).obj Z)).hom z = f ≫ (Res).map ((μ).app Z) ≫ (e).hom.app Z :=
    compactHomAdjointAction_transpose hfull j hj ha hP hder hB T Z f
  have h₁ : (Res).map ((μ).app Z) ≫ (e).hom.app Z ≫ G.map a = a ≫ d ≫ p.inv := by
    apply (cancel_mono p.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  apply (q.app W).toLinearEquiv.injective
  change (q.hom.app W).hom (z ≫ a) =
    (q.hom.app W).hom ((q.inv.app W).hom (f ≫ a ≫ d ≫ p.inv))
  rw [show (q.hom.app W).hom ((q.inv.app W).hom (f ≫ a ≫ d ≫ p.inv)) =
      f ≫ a ≫ d ≫ p.inv from (q.app W).toLinearEquiv.apply_symm_apply _]
  rw [ht, ht₀, Category.assoc, Category.assoc, h₁]

end Transposition

end ClassicalFPP.Representations
