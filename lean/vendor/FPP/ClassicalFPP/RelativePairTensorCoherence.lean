import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.PairTensorHomComplex
import ClassicalFPP.LeftDerivedProjection

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.LieCochain
universe u
variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  (T U : Representations.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local instance relativeTensorCoherenceFinite : FiniteDimensional ℂ (tensorProduct T U hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance relativeTensorCoherenceProjectives : (tensorRight U hB).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB U
local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "J₁" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred T
local notation "J₂" => relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred
  (tensorProduct T U hB)
local notation "FT" => tensorRight T hB
local notation "GU" => tensorRight (finiteDualModule hB U) hB
local notation "GT" => tensorRight (finiteDualModule hB T) hB
local notation "GTU" => tensorRight (finiteDualModule hB (tensorProduct T U hB)) hB

/-- Reassociation identifies the twice-tensored standard relative complex with the product coefficient complex. -/
def relativePairTensorResolutionAssocIso :
    ((tensorRight U hB).mapHomologicalComplex (ComplexShape.down ℕ)).obj (J₁).complex ≅ (J₂).complex :=
  (Functor.mapHomologicalComplexCompIso (tensorRightAssocIso hB T U) (ComplexShape.down ℕ)).app (K)

local notation "aK" => relativePairTensorResolutionAssocIso H P Q hP hi hB hinc hder hQ hred T U

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the relative cochain comparison, successive tensor transpositions agree with transposition
in the tensor product, after the canonical dual coefficient identification. -/
theorem relativePairTensorCochainIso_assoc (V : Representations.{u} P) :
    linearYonedaObjPrecomp (R := ℂ) (aK).hom V ≫
        (tensorHomCochainIso hB U (J₁).complex V).hom ≫
        (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T ((GU).obj V)).hom ≫
        relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
          ((tensorDualCompIso hB T U).hom.app V) =
      (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred (tensorProduct T U hB) V).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  let N := (GT).obj ((GU).obj V)
  let D := (GTU).obj V
  let eN := relativePairCochainEquiv H P Q hP hi hB hinc hder N hQ n
  let eD := relativePairCochainEquiv H P Q hP hi hB hinc hder D hQ n
  let t := tensorDualHomLinearEquiv hB U ((FT).obj ((K).X n)) V
  let s := tensorDualHomLinearEquiv hB T ((K).X n) ((GU).obj V)
  let r := tensorDualHomLinearEquiv hB (tensorProduct T U hB) ((K).X n) V
  let f' := (tensorAssocIso hB ((K).X n) T U).hom ≫ f
  let σ := (tensorDualCompIso hB T U).hom.app V
  change eD (eN.symm (eN (s (t f'))) ≫ σ) = eD (r f)
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg eD
  have h := tensorDualCompIso_transpose hB ((K).X n) T U V f
  rw [Adjunction.comp_homEquiv] at h
  simp only [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
  exact h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reassociation respects the augmentation of the standard relative resolution. -/
theorem relativePairTensorResolutionAssocIso_augmentation :
    (aK).hom.f 0 ≫ (J₂).π.f 0 = (tensorRight U hB).map ((J₁).π.f 0) := by
  let J₀ := relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ hred
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro a t u
  change linearMap ((J₂).π.f 0)
      (linearMap (tensorAssocIso hB ((K).X 0) T U).hom ((a ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u)) =
    (linearMap ((J₁).π.f 0)).rTensor U.V ((a ⊗ₜ[ℂ] t) ⊗ₜ[ℂ] u)
  rw [tensorAssocIso_hom_tmul, LinearMap.rTensor_tmul]
  change (linearMap (J₀.π.f 0) a).down • (t ⊗ₜ[ℂ] u) =
    ((linearMap (J₀.π.f 0) a).down • t) ⊗ₜ[ℂ] u
  simp only [TensorProduct.smul_tmul']

set_option backward.isDefEq.respectTransparency false in
/-- Reassociation is a morphism of the augmented projective resolutions of the product coefficient. -/
def relativePairTensorResolutionAssocHom :
    ProjectiveResolution.Hom ((tensorRight U hB).mapProjectiveResolution (J₁)) (J₂)
      (𝟙 (tensorProduct T U hB)) where
  hom := (aK).hom
  hom_f_zero_comp_π_f_zero := by
    have hπ := LeftDerived.mapProjectiveResolution_augmentation_zero (tensorRight U hB) (J₁)
    have hid := ChainComplex.single₀_map_f_zero (𝟙 (tensorProduct T U hB))
    exact (relativePairTensorResolutionAssocIso_augmentation H P Q hP hi hB hinc hder hQ hred T U).trans
      (hπ.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (fun f ↦ ((tensorRight U hB).mapProjectiveResolution (J₁)).π.f 0 ≫ f) hid.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- The two reassociated projective resolutions induce the same identification with Ext. -/
theorem relativePairTensorResolutionAssocIso_ext [HasExt.{u} (Representations.{u} P)]
    (V : Representations.{u} P) (n : ℕ) :
    HomologicalComplex.homologyMap (linearYonedaObjPrecomp (R := ℂ) (aK).hom V) n ≫
        (projectiveHomologyIsoExt ((tensorRight U hB).mapProjectiveResolution (J₁)) V n).hom =
      (projectiveHomologyIsoExt (J₂) V n).hom := by
  let X := tensorProduct T U hB
  have he : extPrecomposition (R := ℂ) (𝟙 X) V n = 𝟙 (ModuleCat.of ℂ (Abelian.Ext X V n)) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact Abelian.Ext.mk₀_id_comp α
  have h := projectiveHomologyIsoExt_precomp (R := ℂ)
    ((tensorRight U hB).mapProjectiveResolution (J₁)) (J₂) (𝟙 X)
    (relativePairTensorResolutionAssocHom H P Q hP hi hB hinc hder hQ hred T U) V n
  exact h.trans ((congrArg (fun f ↦ (projectiveHomologyIsoExt (J₂) V n).hom ≫ f) he).trans
    (Category.comp_id _))

variable [HasExt.{u} (Representations.{u} P)]

/-- Tensor transposition gives the Ext adjunction using a tensored relative projective resolution. -/
def relativePairTensorExtIso (V : Representations.{u} P) (n : ℕ) :
    ModuleCat.of ℂ (Abelian.Ext (tensorProduct T U hB) V n) ≅
      ModuleCat.of ℂ (Abelian.Ext T ((GU).obj V) n) :=
  (projectiveHomologyIsoExt ((tensorRight U hB).mapProjectiveResolution (J₁)) V n).symm ≪≫
    HomologicalComplex.homologyMapIso (tensorHomCochainIso hB U (J₁).complex V) n ≪≫
    projectiveHomologyIsoExt (J₁) ((GU).obj V) n

/-- Ext from a finite-dimensional module is computed by relative cohomology with dual coefficients. -/
def relativePairExtIsoCohomology (V : Representations.{u} P) (n : ℕ) :
    ModuleCat.of ℂ (Abelian.Ext T V n) ≅
      (relativePairCochainComplex H P Q hP hi hB hinc hder ((GT).obj V) hQ).homology n :=
  (projectiveHomologyIsoExt (J₁) V n).symm ≪≫ HomologicalComplex.homologyMapIso
    (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T V) n

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Ext tensor adjunction agrees with the relative-cohomology tensor transposition. -/
theorem relativePairTensorExtIso_cohomology (V : Representations.{u} P) (n : ℕ) :
    (relativePairTensorExtIso H P Q hP hi hB hinc hder hQ hred T U V n).hom ≫
        (relativePairExtIsoCohomology H P Q hP hi hB hinc hder hQ hred T ((GU).obj V) n).hom ≫
        HomologicalComplex.homologyMap
          (relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
            ((tensorDualCompIso hB T U).hom.app V)) n =
      (relativePairExtIsoCohomology H P Q hP hi hB hinc hder hQ hred (tensorProduct T U hB) V n).hom := by
  let Em := projectiveHomologyIsoExt (R := ℂ) ((tensorRight U hB).mapProjectiveResolution (J₁)) V n
  let E₁ := projectiveHomologyIsoExt (R := ℂ) (J₁) ((GU).obj V) n
  let E₂ := projectiveHomologyIsoExt (R := ℂ) (J₂) V n
  let a := HomologicalComplex.homologyMap (linearYonedaObjPrecomp (R := ℂ) (aK).hom V) n
  let p := HomologicalComplex.homologyMap (tensorHomCochainIso hB U (J₁).complex V).hom n
  let r := HomologicalComplex.homologyMap
    (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred T ((GU).obj V)).hom n
  let s := HomologicalComplex.homologyMap
    (relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ
      ((tensorDualCompIso hB T U).hom.app V)) n
  let t := HomologicalComplex.homologyMap
    (relativePairTensorCochainIso H P Q hP hi hB hinc hder hQ hred (tensorProduct T U hB) V).hom n
  have he : a ≫ Em.hom = E₂.hom :=
    relativePairTensorResolutionAssocIso_ext H P Q hP hi hB hinc hder hQ hred T U V n
  have he' : Em.inv = E₂.inv ≫ a := by
    have h := congrArg (fun f ↦ E₂.inv ≫ f ≫ Em.inv) he
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Iso.inv_hom_id_assoc, Category.comp_id] using h.symm
  have hc : a ≫ p ≫ r ≫ s = t := by
    have h := congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
      (relativePairTensorCochainIso_assoc H P Q hP hi hB hinc hder hQ hred T U V)
    simpa only [HomologicalComplex.homologyMap_comp] using h
  change (Em.inv ≫ p ≫ E₁.hom) ≫ (E₁.inv ≫ r) ≫ s = E₂.inv ≫ t
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [he', Category.assoc, hc]

end ClassicalFPP.LieCochain
