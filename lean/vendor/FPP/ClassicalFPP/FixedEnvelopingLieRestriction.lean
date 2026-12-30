import ClassicalFPP.InvariantEnvelopingMultiplicity
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.RightDerivedRestrictionEndomorphism

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)

/-- An enveloping element fixed by the compact adjoint coaction acts by
a rational compact intertwiner on every coefficient module. -/
theorem fixedEnveloping_action_colinear (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (a : U g)
    (ha : (EnvelopingCoaction.comodule P.adjoint hP).coact a = a ⊗ₜ[ℂ] (1 : A))
    (X : Representations.{u} P) :
    X.coact.comp ((ρ X) a) = (((ρ X) a).rTensor A).comp X.coact := by
  symm
  apply colinear_of_algebraicPoints hA
  intro p v
  have hf : atPoint p (EnvelopingCoaction.comodule P.adjoint hP) a = a := by
    change LinearMap.tensorComponent p.toLinearMap
      ((EnvelopingCoaction.comodule P.adjoint hP).coact a) = a
    rw [ha, LinearMap.tensorComponent_tmul]
    simp
  rw [X.atPoint_envelopingAction hP p a v, hf]

/-- Enveloping evaluation commutes with any linear homomorphism
intertwining the actions of the Lie algebra generators. -/
theorem enveloping_action_natural {X Y : Representations.{u} P}
    (f : X.V →ₗ[ℂ] Y.V)
    (h : ∀ x v, f (X.action x v) = Y.action x (f v))
    (a : U g) (v : X.V) : f ((ρ X) a v) = (ρ Y) a (f v) := by
  induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | «ι» x => simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using h x v
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact f.map_smul c v
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]

variable {H : Type u} [LieRing H] [LieAlgebra ℂ H] {P₀ : GKCoordinates A H} [P₀.Presentation]
  (j : H →ₗ⁅ℂ⁆ g) (hj : j.comp P₀.inclusion = P.inclusion)
  (hc : (j.toLinearMap.rTensor A).comp P₀.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)

local notation "Res" => restrictLieFunctor j hj hc

/-- A compact-invariant enveloping element commuting with the smaller
Lie algebra defines an endomorphism of the Lie restriction functor. -/
def restrictLieFixedEnvelopingEnd
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (a : U g)
    (ha : (EnvelopingCoaction.comodule P.adjoint hP).coact a = a ⊗ₜ[ℂ] (1 : A))
    (hjₐ : ∀ x, Commute a (ι (j x))) : Res ⟶ Res where
  app X := ofMap ((ρ X) a) ⟨fun x v ↦ by
    change (ρ X) a (X.action (j x) v) = X.action (j x) ((ρ X) a v)
    have h := congrArg (ρ X) (hjₐ x).eq
    rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at h
    exact LinearMap.congr_fun h v,
    by
      rw [restrictLieFunctor_coact]
      exact fixedEnveloping_action_colinear hP hA a ha X⟩
  naturality {X Y} f := by
    apply hom_ext
    apply LinearMap.ext
    intro v
    exact (enveloping_action_natural (linearMap f) (morphism_intertwines f).1 a v).symm

theorem restrictLieFixedEnvelopingEnd_apply
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hA : AlgebraicPointsSeparate A) (a : U g)
    (ha : (EnvelopingCoaction.comodule P.adjoint hP).coact a = a ⊗ₜ[ℂ] (1 : A))
    (hjₐ : ∀ x, Commute a (ι (j x))) (X : Representations.{u} P) (v : X.V) :
    linearMap ((restrictLieFixedEnvelopingEnd j hj hc hP hA a ha hjₐ).app X) v = (ρ X) a v :=
  rfl

end ClassicalFPP.Representations

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion) (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (dp : ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
    LinearMap.tensorComponent (tangentFunctional C D) (P.adjoint.coact x) = ⁅P.inclusion D, x⁆)
  (dq : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
    LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact x) = ⁅Q.inclusion D, x⁆)
  (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "Γ₀" => zuckermanFunctor (Q := Q₀) hP₀ s.coordinate.toCoalgHom.toLinearMap
local notation "θ" => zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀
local notation "ρ" X => UniversalEnvelopingAlgebra.lift ℂ (Representations.action X)

variable (a : UniversalEnvelopingAlgebra ℂ g)
  (ha : (EnvelopingCoaction.comodule P.adjoint hP).coact a = a ⊗ₜ[ℂ] (1 : C))
  (hb : (EnvelopingCoaction.comodule Q.adjoint hQ).coact a = a ⊗ₜ[ℂ] (1 : B))
  (hk : ∀ x : H, Commute a (UniversalEnvelopingAlgebra.ι ℂ (H.incl x)))

local notation "α" => restrictLieFixedEnvelopingEnd H.incl ip hp hP hC a ha hk
local notation "β" => restrictLieFixedEnvelopingEnd H.incl iq hq hQ hB a hb hk

/-- The canonical restriction comparison intertwines the invariant enveloping
action before derivation. Both sides have the same image under the compact
Zuckerman counit. -/
theorem zuckermanLieRestriction_fixedEnveloping (Y : Representations.{u} Q) :
    (α).app ((Γ).obj Y) ≫ (θ).hom.app Y =
      (θ).hom.app Y ≫ (Γ₀).map ((β).app Y) := by
  let adj := restrictCompactZuckermanAdjunction r hP
  let adj₀ := restrictCompactZuckermanAdjunction s hP₀
  apply (adj₀.homEquiv ((L).obj ((Γ).obj Y)) ((L₀).obj Y)).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  apply hom_ext
  apply LinearMap.ext
  intro v
  have hε (w : ((Γ).obj Y).V) :=
    zuckermanLieRestrictionIso_counit H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ Y w
  have he := adj₀.counit.naturality ((β).app Y)
  change ((restrictCompactFunctor s).map ((Γ₀).map ((β).app Y))) ≫
      adj₀.counit.app ((L₀).obj Y) = adj₀.counit.app ((L₀).obj Y) ≫ (β).app Y at he
  have hmap (w : ((Γ₀).obj ((L₀).obj Y)).V) :
      linearMap (adj₀.counit.app ((L₀).obj Y))
        (linearMap ((Γ₀).map ((β).app Y)) w) =
      (ρ Y) a (linearMap (adj₀.counit.app ((L₀).obj Y)) w) :=
    LinearMap.congr_fun (congrArg linearMap he) w
  change linearMap (adj₀.counit.app ((L₀).obj Y))
      (linearMap ((θ).hom.app Y) ((ρ ((Γ).obj Y)) a v)) =
    linearMap (adj₀.counit.app ((L₀).obj Y))
      (linearMap ((Γ₀).map ((β).app Y)) (linearMap ((θ).hom.app Y) v))
  have hleft := hε ((ρ ((Γ).obj Y)) a v)
  have hright := hmap (linearMap ((θ).hom.app Y) v)
  have hnat := enveloping_action_natural (linearMap (adj.counit.app Y))
    (morphism_intertwines (adj.counit.app Y)).1 a v
  exact hleft.trans (hnat.trans ((congrArg ((ρ Y) a) (hε v).symm).trans hright.symm))

/-- The action of a compact-invariant enveloping element on the right
derived Zuckerman module equals the endomorphism obtained by applying
the derived functor for the smaller Lie algebra to the coefficient action. -/
theorem zuckermanDerivedLieRestriction_fixedEnveloping
    (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint) (Y : Representations.{u} Q) (n : ℕ) :
    let D := zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n
    let D₀ := zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap n
    let E := zuckermanDerivedLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ hQ₀ n
    (α).app (D.obj Y) ≫ E.hom.app Y = E.hom.app Y ≫ D₀.map ((β).app Y) := by
  letI := enoughInjectives hQ
  letI := enoughInjectives hQ₀
  letI : (L).PreservesHomology := restrictLie_preservesHomology H P P₀ hP hp ip dp
  letI : (L₀).PreservesHomology := restrictLie_preservesHomology H Q Q₀ hQ hq iq dq
  letI : (L₀).PreservesInjectiveObjects := restrictLie_preservesInjectiveObjects H Q Q₀ hQ hq iq dq
  exact RightDerived.projectionIso_endomorphism_naturality (θ) (α) (β)
    (zuckermanLieRestriction_fixedEnveloping H r s hrs hC hB hP hQ hp hq ip iq dp dq hP₀
      a ha hb hk) Y n

end ClassicalFPP.RationalInduction
