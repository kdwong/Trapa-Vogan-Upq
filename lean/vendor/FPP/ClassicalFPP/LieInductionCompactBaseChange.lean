import ClassicalFPP.LieInductionCompactRestriction
import ClassicalFPP.RightDerivedProjection
import ClassicalFPP.ZuckermanDerived
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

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
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (dp : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆)
  (dq : letI := Q.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅Q.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "I" => lieInductionFunctor H P P₀ hP hp ip dp
local notation "I₀" => lieInductionFunctor H Q Q₀ hQ hq iq dq
local notation "R" => restrictCompactFunctor r
local notation "R₀" => restrictCompactFunctor s

variable (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "Γ₀" => zuckermanFunctor (Q := Q₀) hP₀ s.coordinate.toCoalgHom.toLinearMap

set_option maxHeartbeats 700000 in
/-- Restriction of the Lie algebra action commutes with ordinary Zuckerman induction. -/
def zuckermanLieRestrictionIso : Γ ⋙ L ≅ L₀ ⋙ Γ₀ := by
  let a := (lieInductionAdjunction H P P₀ hP hp ip dp).comp
    (restrictCompactZuckermanAdjunction r hP)
  let b := (restrictCompactZuckermanAdjunction s hP₀).comp
    (lieInductionAdjunction H Q Q₀ hQ hq iq dq)
  let e := lieInductionCompactRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq
  exact (a.ofNatIsoLeft e).rightAdjointUniq b

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Lie-restriction comparison carries the compact Zuckerman
counit to the ambient counit on the common underlying vector spaces. -/
theorem zuckermanLieRestrictionIso_counit (Y : Representations.{u} Q) (v : ((Γ).obj Y).V) :
    linearMap ((restrictCompactZuckermanAdjunction s hP₀).counit.app ((L₀).obj Y))
        (linearMap ((zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀).hom.app Y) v) =
      linearMap ((restrictCompactZuckermanAdjunction r hP).counit.app Y) v := by
  let X := (L).obj ((Γ).obj Y)
  let Z := (R₀).obj X
  let aI := lieInductionAdjunction H P P₀ hP hp ip dp
  let aR := restrictCompactZuckermanAdjunction r hP
  let bI := lieInductionAdjunction H Q Q₀ hQ hq iq dq
  let bR := restrictCompactZuckermanAdjunction s hP₀
  let e := lieInductionCompactRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq
  let A := (aI.comp aR).ofNatIsoLeft e
  let B := bR.comp bI
  let θ := (zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀).hom.app Y
  let f := (bR.homEquiv X ((L₀).obj Y)).symm θ
  let g := (aI.homEquiv X ((Γ).obj Y)).symm (𝟙 X)
  have hc := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app A B Y
  rw [← Adjunction.homEquiv_symm_id A Y] at hc
  dsimp only [A, B] at hc
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv] at hc
  have h : (bI.homEquiv Z Y).symm f =
      e.inv.app X ≫ (aR.homEquiv ((I).obj X) Y).symm g := hc
  have hf : linearMap ((bI.homEquiv Z Y).symm f) (compactLieInducedGenerator H Z.action v) =
      linearMap f v := by
    have hb : bI.homEquiv = lieInducedHomEquiv H Q Q₀ hQ hq iq dq := by
      dsimp only [bI, lieInductionAdjunction]
      exact Adjunction.mkOfHomEquiv_homEquiv _
    rw [hb]
    have he := (lieInducedHomEquiv H Q Q₀ hQ hq iq dq Z Y).apply_symm_apply f
    exact congrArg (fun k : Z ⟶ (L₀).obj Y ↦ linearMap k v) he
  have hg : linearMap g (compactLieInducedGenerator H X.action v) = v := by
    have ha : aI.homEquiv = lieInducedHomEquiv H P P₀ hP hp ip dp := by
      dsimp only [aI, lieInductionAdjunction]
      exact Adjunction.mkOfHomEquiv_homEquiv _
    change linearMap ((aI.homEquiv X ((Γ).obj Y)).symm (𝟙 X))
        (compactLieInducedGenerator H X.action v) = v
    rw [ha]
    have he := (lieInducedHomEquiv H P P₀ hP hp ip dp X ((Γ).obj Y)).apply_symm_apply (𝟙 X)
    exact congrArg (fun k : X ⟶ X ↦ linearMap k v) he
  have hv := congrArg (fun k : (I₀).obj Z ⟶ Y ↦
    linearMap k (compactLieInducedGenerator H Z.action v)) h
  rw [hf] at hv
  have hε : (aR.homEquiv ((I).obj X) Y).symm g = (R).map g ≫ aR.counit.app Y :=
    aR.homEquiv_counit _ _ _
  rw [hε] at hv
  have he : linearMap (e.inv.app X) (compactLieInducedGenerator H Z.action v) =
      compactLieInducedGenerator H X.action v :=
    lieInductionCompactRestrictionIso_inv_generator H r s hrs hB hP hQ hp hq ip iq dp dq X v
  change linearMap f v =
    linearMap (aR.counit.app Y) (linearMap g
      (linearMap (e.inv.app X) (compactLieInducedGenerator H Z.action v))) at hv
  rw [he] at hv
  change linearMap f v =
    linearMap (aR.counit.app Y) (linearMap g (compactLieInducedGenerator H X.action v)) at hv
  rw [hg] at hv
  exact hv

set_option maxHeartbeats 400000 in
/-- Under the ordinary Lie-restriction comparison, the compact adjunction
evaluates to the ambient adjunction on the common underlying vector spaces. -/
theorem zuckermanLieRestrictionIso_homEquiv_symm
    (W : Representations.{u} P) (Y : Representations.{u} Q) (f : W ⟶ (Γ).obj Y) :
    linearMap (((restrictCompactZuckermanAdjunction s hP₀).homEquiv ((L).obj W) ((L₀).obj Y)).symm
      ((L).map f ≫ (zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀).hom.app Y)) =
    linearMap (((restrictCompactZuckermanAdjunction r hP).homEquiv W Y).symm f) := by
  apply LinearMap.ext
  intro v
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  exact zuckermanLieRestrictionIso_counit H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ Y
    (linearMap f v)

set_option maxHeartbeats 850000 in
/-- Lie restriction commutes with right derived Zuckerman induction in every degree. -/
def zuckermanDerivedLieRestrictionIso
    (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint) (n : ℕ) :
    zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap n ⋙ L ≅
      L₀ ⋙ zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap n := by
  letI : EnoughInjectives (Representations.{u} Q) := enoughInjectives hQ
  letI : EnoughInjectives (Representations.{u} Q₀) := enoughInjectives hQ₀
  letI : (L).PreservesHomology := restrictLie_preservesHomology H P P₀ hP hp ip dp
  letI : (L₀).PreservesHomology := restrictLie_preservesHomology H Q Q₀ hQ hq iq dq
  letI : (L₀).PreservesInjectiveObjects := restrictLie_preservesInjectiveObjects H Q Q₀ hQ hq iq dq
  exact RightDerived.projectionIso Γ L L₀
    (zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀) n

end ClassicalFPP.RationalInduction
