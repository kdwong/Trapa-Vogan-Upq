import ClassicalFPP.PairTensorExtCoherence
import ClassicalFPP.PairTensorDualRestrictionComparison

noncomputable section

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B) (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  {P' : GKCoordinates A g} [P'.Presentation] (r : GKCoordinates.CompactRestriction P' P)
  (hA : AlgebraicPointsSeparate A)
  (W U : Representations.{u} P') [FiniteDimensional ℂ W.V] [FiniteDimensional ℂ U.V]
  [HasExt.{u} (Representations.{u} P)]

local notation "W₀" => restrictCompact r W
local notation "U₀" => restrictCompact r U
local notation "WU" => tensorProduct W U hA
local notation "WU₀" => restrictCompact r (WU)
local notation "G₀" => tensorRight (finiteDualModule hB (U₀)) hB
local notation "E" => relativePairExtIsoCohomology H P Q hP hi hB hinc hder hQ hred
local notation "Co" => relativePairCoefficientCochainMap H P Q hP hi hB hinc hder hQ

local instance zuckermanRelativeFirstFinite : FiniteDimensional ℂ (W₀).V :=
  inferInstanceAs (FiniteDimensional ℂ W.V)

local instance zuckermanRelativeSecondFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)

local instance zuckermanRelativeProductFinite : FiniteDimensional ℂ (WU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

local instance zuckermanRelativeRestrictedProductFinite :
    FiniteDimensional ℂ (tensorProduct (W₀) (U₀) hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

private abbrev restrictedTensorSourceInv : tensorProduct (W₀) (U₀) hB ⟶ (WU₀) :=
  ((restrictCompactTensorIso r hA hB U).app W).inv

local notation "c" => restrictedTensorSourceInv P hB r hA W U

set_option maxHeartbeats 1250000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Ext transposition for the Zuckerman tensor projection agrees with
the relative-cohomology transposition after restriction of the tensor source. -/
theorem zuckermanRelativeTensorExt_comparison (V : Representations.{u} P)
    (I : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    (zuckermanRestrictedTensorExtIso r hA hB U W V I n).hom ≫
        ((E) (W₀) ((G₀).obj V) n).hom ≫
        HomologicalComplex.homologyMap ((Co) ((tensorDualCompIso hB (W₀) (U₀)).hom.app V)) n =
      ((E) (WU₀) V n).hom ≫
        HomologicalComplex.homologyMap
          ((Co) (tensorRightFactorMap hB V (finiteDualModuleMap hB (c)))) n := by
  let a := extPrecomposition (R := ℂ) (c) V n
  let t := relativePairTensorExtIso H P Q hP hi hB hinc hder hQ hred (W₀) (U₀) V n
  have he : (zuckermanRestrictedTensorExtIso r hA hB U W V I n).hom = a ≫ t.hom :=
    (zuckermanRestrictedTensorExtIso_canonical r hA hB U W V I n).trans
      (congrArg (a ≫ ·) (relativePairTensorExtIso_canonical H P Q hP hi hB hinc hder
        hQ hred (W₀) (U₀) V n).symm)
  have ht := relativePairTensorExtIso_cohomology H P Q hP hi hB hinc hder hQ hred (W₀) (U₀) V n
  calc
    _ = a ≫ ((E) (tensorProduct (W₀) (U₀) hB) V n).hom := by
      rw [he, Category.assoc]
      exact congrArg (a ≫ ·) ht
    _ = _ := relativePairExtIsoCohomology_precomp H P Q hP hi hB hinc hder hQ hred
      (tensorProduct (W₀) (U₀) hB) (WU₀) (c) V n

section Compact

variable (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
  (hfull : Function.Surjective P'.inclusion) (hAred : IsLinearlyReductive.{u} A)

local notation "RΓ" => zuckermanDerived hP' hP r.coordinate.toCoalgHom.toLinearMap
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op W)
local notation "C" => zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder
  hQ hred r hP' hfull hAred
local notation "A" => zuckermanCompactHomIsoExt hP' hP r hfull hAred

local instance zuckermanRelativeAmbientProductFinite : FiniteDimensional ℂ (WU).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

local instance zuckermanRelativeFunctorProductFinite :
    FiniteDimensional ℂ ((restrictCompactFunctor r).obj (WU)).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

set_option backward.isDefEq.respectTransparency false in
private theorem zuckermanCompactHomIsoRelativeCohomology_factor
    (V : Representations.{u} P) (I : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    ((C) W V I n).hom = ((A) W V I n).hom ≫ ((E) (W₀) V n).hom := by
  let J := relativePairProjectiveResolutionTensor H P Q hP hi hB hinc hder hQ hred (W₀)
  let a := ((A) W V I n).hom
  let b := (projectiveHomologyIsoExt (R := ℂ) J V n).inv
  let d := HomologicalComplex.homologyMap (relativePairTensorCochainIso H P Q hP hi hB hinc hder
    hQ hred (W₀) V).hom n
  change (a ≫ b) ≫ d = a ≫ b ≫ d
  exact Category.assoc a b d

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
omit [HasExt.{u} (Representations.{u} P)] in
/-- The actual derived Zuckerman projection intertwines tensor transposition
on compact multiplicities with the corresponding maps on relative cohomology. -/
theorem zuckermanCompactHomIsoRelativeCohomology_projection (V : Representations.{u} P)
    (I : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    (tensorRightHomIso hA W U).hom.app ((RΓ n).obj V) ≫
        (F).map (zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n).hom ≫
        ((C) W ((G₀).obj V) (zuckermanTensorDualResolution r hB U V I) n).hom ≫
        HomologicalComplex.homologyMap ((Co) ((tensorDualCompIso hB (W₀) (U₀)).hom.app V)) n =
      ((C) (WU) V I n).hom ≫ HomologicalComplex.homologyMap
        ((Co) (tensorRightFactorMap hB V (finiteDualModuleMap hB (c)))) n := by
  let _ := enoughInjectives hP
  let _ : HasExt.{u} (Representations.{u} P) :=
    @hasExt_of_enoughInjectives (Representations.{u} P) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
  let _ : Projective W := projective_of_full_compact hfull hAred W
  let _ : Projective (WU) := projective_of_full_compact hfull hAred (WU)
  let I₀ := zuckermanTensorDualResolution r hB U V I
  let t := (tensorRightHomIso hA W U).hom.app ((RΓ n).obj V)
  let p := (F).map (zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n).hom
  let E₀ := ((E) (W₀) ((G₀).obj V) n).hom
  let a₀ := ((A) W ((G₀).obj V) I₀ n).hom
  let a := ((A) (WU) V I n).hom
  let b := (zuckermanRestrictedTensorExtIso r hA hB U W V I n).hom
  let δ := HomologicalComplex.homologyMap
    ((Co) ((tensorDualCompIso hB (W₀) (U₀)).hom.app V)) n
  let δ' := HomologicalComplex.homologyMap
    ((Co) (tensorRightFactorMap hB V (finiteDualModuleMap hB (c)))) n
  have h₁ : t ≫ p ≫ a₀ = a ≫ b :=
    zuckermanDerivedTensorExtIso_square r hA hB U hP' hP W V I n
  have h₂ : b ≫ E₀ ≫ δ = ((E) (WU₀) V n).hom ≫ δ' :=
    zuckermanRelativeTensorExt_comparison H P Q hP hi hB hinc hder hQ hred r hA W U V I n
  have hC₀ : ((C) W ((G₀).obj V) I₀ n).hom = a₀ ≫ E₀ :=
    zuckermanCompactHomIsoRelativeCohomology_factor H P Q hP hi hB hinc hder hQ hred r W
      hP' hfull hAred ((G₀).obj V) I₀ n
  have hC : ((C) (WU) V I n).hom = a ≫ ((E) (WU₀) V n).hom :=
    zuckermanCompactHomIsoRelativeCohomology_factor H P Q hP hi hB hinc hder hQ hred r (WU)
      hP' hfull hAred V I n
  change t ≫ p ≫ ((C) W ((G₀).obj V) I₀ n).hom ≫ δ = ((C) (WU) V I n).hom ≫ δ'
  rw [hC₀, hC]
  simpa only [Category.assoc] using
    (congrArg (· ≫ E₀ ≫ δ) h₁).trans
      ((Category.assoc a b (E₀ ≫ δ)).trans (congrArg (a ≫ ·) h₂))

local notation "GW₀" => tensorRight (finiteDualModule hB (W₀)) hB
local notation "CoF" => relativePairCoefficientCochainFunctor H P Q hP hi hB hinc hder hQ

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
omit [HasExt.{u} (Representations.{u} P)] in
/-- The Zuckerman multiplicity comparison with relative cohomology is
independent of the chosen injective resolution. -/
theorem zuckermanCompactHomIsoRelativeCohomology_resolution (V : Representations.{u} P)
    (I I' : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    ((C) W V I n).hom = ((C) W V I' n).hom := by
  let _ := enoughInjectives hP
  let _ : HasExt.{u} (Representations.{u} P) :=
    @hasExt_of_enoughInjectives (Representations.{u} P) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
  let ψ : InjectiveResolution.Hom I' I (𝟙 V) :=
    { hom := InjectiveResolution.desc (𝟙 V) I I'
      ι_f_zero_comp_hom_f_zero := by
        rw [CochainComplex.single₀_map_f_zero]
        exact InjectiveResolution.desc_commutes_zero (𝟙 V) I I' }
  have h := zuckermanCompactHomIsoRelativeCohomology_naturality H P Q hP hi hB hinc hder hQ hred
    r hP' hfull hAred W V I' (𝟙 V) I ψ n
  change (F).map (((RΓ) n).map (𝟙 V)) ≫ ((C) W V I n).hom =
    ((C) W V I' n).hom ≫ HomologicalComplex.homologyMap ((Co) ((GW₀).map (𝟙 V))) n at h
  have hCo : (Co) (𝟙 ((GW₀).obj V)) = 𝟙 _ := (CoF).map_id _
  rw [((RΓ) n).map_id, (F).map_id, (GW₀).map_id, hCo,
    HomologicalComplex.homologyMap_id, Category.id_comp] at h
  exact h.trans (Category.comp_id ((C) W V I' n).hom)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
omit [HasExt.{u} (Representations.{u} P)] in
/-- A morphism into a tensor coefficient acts on Zuckerman multiplicities
through its corresponding morphism of relative cohomology coefficients. -/
theorem zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient (V : Representations.{u} P)
    (a : V ⟶ (G₀).obj V) (I : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    (F).map ((RΓ n).map a ≫ (zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n).inv) ≫
      (tensorRightHomIso hA W U).inv.app ((RΓ n).obj V) ≫
      ((C) (WU) V I n).hom ≫ HomologicalComplex.homologyMap
        ((Co) (tensorRightFactorMap hB V (finiteDualModuleMap hB (c)))) n =
    ((C) W V I n).hom ≫ HomologicalComplex.homologyMap
      ((Co) ((GW₀).map a ≫ (tensorDualCompIso hB (W₀) (U₀)).hom.app V)) n := by
  let _ := enoughInjectives hP
  let _ : HasExt.{u} (Representations.{u} P) :=
    @hasExt_of_enoughInjectives (Representations.{u} P) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} P))) _
  let I₀ := zuckermanTensorDualResolution r hB U V I
  let ξ := tensorRightHomIso hA W U
  let Y := (RΓ n).obj V
  let p := zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n
  let φ : InjectiveResolution.Hom I I₀ a :=
    { hom := InjectiveResolution.desc a I₀ I
      ι_f_zero_comp_hom_f_zero := by
        rw [CochainComplex.single₀_map_f_zero]
        exact InjectiveResolution.desc_commutes_zero a I₀ I }
  let δ := HomologicalComplex.homologyMap
    ((Co) ((tensorDualCompIso hB (W₀) (U₀)).hom.app V)) n
  let e := HomologicalComplex.homologyMap
    ((Co) (tensorRightFactorMap hB V (finiteDualModuleMap hB (c)))) n
  let σ := HomologicalComplex.homologyMap ((Co) ((GW₀).map a)) n
  let q := ((C) W ((G₀).obj V) I₀ n).hom
  have hp : ξ.hom.app Y ≫ (F).map p.hom ≫ q ≫ δ = ((C) (WU) V I n).hom ≫ e :=
    zuckermanCompactHomIsoRelativeCohomology_projection H P Q hP hi hB hinc hder hQ hred
      r hA W U hP' hfull hAred V I n
  have hq : (F).map ((RΓ n).map a) ≫ q = ((C) W V I n).hom ≫ σ :=
    zuckermanCompactHomIsoRelativeCohomology_naturality H P Q hP hi hB hinc hder hQ hred
      r hP' hfull hAred W V I a I₀ φ n
  have hσ : σ ≫ δ = HomologicalComplex.homologyMap
      ((Co) ((GW₀).map a ≫ (tensorDualCompIso hB (W₀) (U₀)).hom.app V)) n := by
    let f := (GW₀).map a
    let g := (tensorDualCompIso hB (W₀) (U₀)).hom.app V
    have hf : (Co) (f ≫ g) = (Co) f ≫ (Co) g := (CoF).map_comp f g
    exact (HomologicalComplex.homologyMap_comp ((Co) f) ((Co) g) n).symm.trans
      (congrArg (fun v ↦ HomologicalComplex.homologyMap v n) hf.symm)
  change (F).map ((RΓ n).map a ≫ p.inv) ≫ ξ.inv.app Y ≫ ((C) (WU) V I n).hom ≫ e = _
  rw [← hσ, Functor.map_comp, ← hp]
  have hi₀ : (F).map p.inv ≫ (F).map p.hom = 𝟙 _ :=
    ((F).map_comp p.inv p.hom).symm.trans ((congrArg ((F).map) p.inv_hom_id).trans ((F).map_id _))
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hi₀, reassoc_of% hq]

local notation "CoH" n => (CoF) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n

set_option maxHeartbeats 1850000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
omit [HasExt.{u} (Representations.{u} P)] in
/-- The coefficient action on a Zuckerman multiplicity is expressed with
the contragredient of the restricted tensor product. -/
theorem zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient_restricted
    (V : Representations.{u} P) (a : V ⟶ (G₀).obj V) (I : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    (F).map ((RΓ n).map a ≫ (zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n).inv) ≫
      (tensorRightHomIso hA W U).inv.app ((RΓ n).obj V) ≫ ((C) (WU) V I n).hom =
    ((C) W V I n).hom ≫ (CoH n).map
      ((GW₀).map a ≫ (restrictCompactTensorDualCompIso r hA hB W U).hom.app V) := by
  let e := restrictCompactTensorSourceDualIso r hA hB W U
  let d := (tensorRightFactorIso hB e.symm).app V
  let k := restrictCompactTensorDualCompIso r hA hB W U
  have hk : k.hom.app V ≫ d.hom = (tensorDualCompIso hB (W₀) (U₀)).hom.app V :=
    restrictCompactTensorDualCompIso_cancel r hA hB W U V
  have h := zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient H P Q hP hi hB hinc hder
    hQ hred r hA W U hP' hfull hAred V a I n
  have hK : (CoH n).map ((GW₀).map a ≫ k.hom.app V) ≫ (CoH n).map d.hom =
      (CoH n).map ((GW₀).map a ≫ (tensorDualCompIso hB (W₀) (U₀)).hom.app V) :=
    ((CoH n).map_comp _ _).symm.trans
      (congrArg ((CoH n).map) ((Category.assoc _ _ _).trans (congrArg ((GW₀).map a ≫ ·) hk)))
  apply (cancel_mono ((CoH n).map d.hom)).mp
  let m := (F).map ((RΓ n).map a ≫ (zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n).inv)
  let t := (tensorRightHomIso hA W U).inv.app ((RΓ n).obj V)
  let c₁ := ((C) (WU) V I n).hom
  let c₀ := ((C) W V I n).hom
  let f := (CoH n).map ((GW₀).map a ≫ k.hom.app V)
  let z := (CoH n).map d.hom
  let h' := (CoH n).map ((GW₀).map a ≫ (tensorDualCompIso hB (W₀) (U₀)).hom.app V)
  change (m ≫ t ≫ c₁) ≫ z = (c₀ ≫ f) ≫ z
  calc
    _ = m ≫ t ≫ c₁ ≫ z := by simp only [Category.assoc]
    _ = c₀ ≫ h' := h
    _ = c₀ ≫ f ≫ z := congrArg (c₀ ≫ ·) hK.symm
    _ = _ := (Category.assoc c₀ f z).symm

end Compact

end ClassicalFPP.LieCochain
