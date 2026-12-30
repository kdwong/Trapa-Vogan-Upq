import ClassicalFPP.CommutingRestrictions
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.ZuckermanTensorCounit
import ClassicalFPP.RightDerivedCoherence

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

open TauCeti.Comodule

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
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (dp : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C D) x = ⁅P.inclusion D, x⁆)
  (dq : letI := Q.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅Q.inclusion D, x⁆)
  (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "R" => restrictCompactFunctor r
local notation "R₀" => restrictCompactFunctor s
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "Γ₀" => zuckermanFunctor (Q := Q₀) hP₀ s.coordinate.toCoalgHom.toLinearMap

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "T₀" => restrictCompact r T
local notation "Tₖ" => Functor.obj (L) T
local notation "T₀ₖ" => restrictCompact s (Tₖ)
local notation "Tₖ₀" => Functor.obj (L₀) (T₀)

local instance tensorRestrictionFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance tensorLieFinite : FiniteDimensional ℂ (Tₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance tensorLieRestrictionFinite : FiniteDimensional ℂ (T₀ₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance tensorRestrictionLieFinite : FiniteDimensional ℂ (Tₖ₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "Gₖ" => tensorRight (finiteDualModule hC (Tₖ)) hC
local notation "G₀ₖ" => tensorRight (finiteDualModule hB (T₀ₖ)) hB

set_option maxHeartbeats 500000 in
private def compactLieRestrictedDualIso :
    finiteDualModule hB (Tₖ₀) ≅ finiteDualModule hB (T₀ₖ) := by
  let e := restrictCompactLieIsoApp H r s hrs hp hq ip iq T
  refine ⟨finiteDualModuleMap hB e.hom, finiteDualModuleMap hB e.inv, ?_, ?_⟩
  all_goals
    apply hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro v
    rfl

/-- The restricted inducing coefficient carries the same contragredient tensor factor. -/
def zuckermanLieRestrictionCoefficientIso :
    (G₀) ⋙ (L₀) ≅ (L₀) ⋙ (G₀ₖ) :=
  restrictLieTensorDualIso H.incl iq hq hB (T₀) ≪≫
    Functor.isoWhiskerLeft (L₀) (tensorRightFactorIso hB
      (compactLieRestrictedDualIso H r s hrs hB hp hq ip iq T))

local notation "θ" => zuckermanLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀
local notation "p" => zuckermanTensorDualIso r hC hB T hP
local notation "p₀" => zuckermanTensorDualIso s hC hB (Tₖ) hP₀
local notation "a" => restrictCompactZuckermanAdjunction r hP
local notation "a₀" => restrictCompactZuckermanAdjunction s hP₀
local notation "k" => zuckermanLieRestrictionCoefficientIso H r s hrs hB hp hq ip iq T
local notation "e" => restrictLieTensorDualIso H.incl ip hp hC T

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary tensor projection commutes with restriction of the Lie algebra action. -/
theorem zuckermanLieRestrictionTensor_square (Y : Representations.{u} Q) :
    (L).map ((p).hom.app Y) ≫ (θ).hom.app ((G₀).obj Y) ≫ (Γ₀).map ((k).hom.app Y) =
      (e).hom.app ((Γ).obj Y) ≫ (Gₖ).map ((θ).hom.app Y) ≫ (p₀).hom.app ((L₀).obj Y) := by
  let S := (L).obj ((G).obj ((Γ).obj Y))
  let V := (G₀ₖ).obj ((L₀).obj Y)
  apply ((a₀).homEquiv S V).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hn : (R₀).map ((Γ₀).map ((k).hom.app Y)) ≫ (a₀).counit.app V =
      (a₀).counit.app ((L₀).obj ((G₀).obj Y)) ≫ (k).hom.app Y :=
    (a₀).counit.naturality ((k).hom.app Y)
  rw [hn, zuckermanTensorDualIso_counit s hC hB (Tₖ) hP₀ ((L₀).obj Y)]
  apply hom_ext
  apply TensorProduct.ext'
  intro x f
  let z := linearMap ((p).hom.app Y) (x ⊗ₜ[ℂ] f)
  change linearMap ((k).hom.app Y) (linearMap ((a₀).counit.app ((L₀).obj ((G₀).obj Y)))
      (linearMap ((θ).hom.app ((G₀).obj Y)) z)) =
    linearMap ((a₀).counit.app ((L₀).obj Y)) (linearMap ((θ).hom.app Y) x) ⊗ₜ[ℂ] f
  rw [zuckermanLieRestrictionIso_counit H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ ((G₀).obj Y) z,
    zuckermanLieRestrictionIso_counit H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ Y x]
  let D := (R).obj ((G).obj ((Γ).obj Y))
  have h := congrArg (fun m : D ⟶ (G₀).obj Y ↦ linearMap m (x ⊗ₜ[ℂ] f))
    (zuckermanTensorDualIso_counit r hC hB T hP Y)
  change linearMap ((a).counit.app ((G₀).obj Y)) z =
    linearMap ((a).counit.app Y) x ⊗ₜ[ℂ] f at h
  rw [h]
  rfl

section Derived

variable (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint)

local notation "DΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "DΓ₀" => zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap
local notation "Θ" => zuckermanDerivedLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ hQ₀

attribute [local instance] preservesHomology_comp

/-- Restriction of an injective coefficient resolution to the smaller Lie algebra. -/
def zuckermanLieRestrictionResolution (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) : CategoryTheory.InjectiveResolution ((L₀).obj Y) := by
  let _ : (L₀).PreservesHomology := restrictLie_preservesHomology H Q Q₀ hQ hq iq dq
  let _ : (L₀).PreservesInjectiveObjects := restrictLie_preservesInjectiveObjects H Q Q₀ hQ hq iq dq
  exact RightDerived.mapInjectiveResolution (L₀) I

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived Zuckerman tensor projection commutes with restriction of the Lie algebra action. -/
theorem zuckermanDerivedLieRestrictionTensor_square (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (L).map (zuckermanDerivedTensorDualIsoObj r hC hB T hP hQ Y I n).hom ≫
        ((Θ) n).hom.app ((G₀).obj Y) ≫ ((DΓ₀) n).map ((k).hom.app Y) =
      (e).hom.app ((DΓ n).obj Y) ≫ (Gₖ).map (((Θ) n).hom.app Y) ≫
        (zuckermanDerivedTensorDualIsoObj s hC hB (Tₖ) hP₀ hQ₀ ((L₀).obj Y)
          (zuckermanLieRestrictionResolution H hQ hq iq dq Y I) n).hom := by
  let _ := enoughInjectives hQ
  let _ := enoughInjectives hQ₀
  let _ : (L).PreservesHomology := restrictLie_preservesHomology H P P₀ hP hp ip dp
  let _ : (L₀).PreservesHomology := restrictLie_preservesHomology H Q Q₀ hQ hq iq dq
  let _ : (L₀).PreservesInjectiveObjects := restrictLie_preservesInjectiveObjects H Q Q₀ hQ hq iq dq
  let _ : (G₀).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorDualAdjunction hB (T₀))
  let _ : (G₀ₖ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorDualAdjunction hB (T₀ₖ))
  let I₁ := RightDerived.mapInjectiveResolution (G₀) I
  let I₂ := RightDerived.mapInjectiveResolution (L₀) I
  let p₁ := RightDerived.projectionIsoObj (Γ) (G) (G₀) (p) n I
  let p₂ := RightDerived.projectionIsoObj (Γ) (L) (L₀) (θ) n I
  let q₁ := RightDerived.projectionIsoObj (Γ) (L) (L₀) (θ) n I₁
  let q₂ := RightDerived.projectionIsoObj (Γ₀) (Gₖ) (G₀ₖ) (p₀) n I₂
  have hθ₁ : ((Θ) n).hom.app ((G₀).obj Y) = q₁.hom :=
    RightDerived.projectionIso_hom_app_eq (θ) I₁ n
  have hθ₂ : ((Θ) n).hom.app Y = p₂.hom :=
    RightDerived.projectionIso_hom_app_eq (θ) I n
  have hc := RightDerived.projectionIsoObj_square (p) (θ) (θ) (p₀) (e).hom (k).hom
    (fun V ↦ by
      change (e).hom.app ((Γ).obj V) ≫
          (𝟙 _ ≫ (Gₖ).map ((θ).hom.app V) ≫ 𝟙 _ ≫ (p₀).hom.app ((L₀).obj V)) =
        (𝟙 _ ≫ (L).map ((p).hom.app V) ≫ 𝟙 _ ≫ (θ).hom.app ((G₀).obj V)) ≫
          (Γ₀).map ((k).hom.app V)
      simp only [Category.id_comp, Category.assoc]
      exact (zuckermanLieRestrictionTensor_square H r s hrs hC hB hP hQ
        hp hq ip iq dp dq hP₀ T V).symm) I n
  rw [hθ₁, hθ₂]
  change (L).map p₁.hom ≫ q₁.hom ≫ ((DΓ₀) n).map ((k).hom.app Y) =
    (e).hom.app ((DΓ n).obj Y) ≫ (Gₖ).map p₂.hom ≫ q₂.hom
  exact (Category.assoc _ _ _).symm.trans hc

end Derived

end ClassicalFPP.RationalInduction
