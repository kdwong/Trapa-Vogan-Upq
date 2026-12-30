import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import ClassicalFPP.MapHomologyComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory

namespace ClassicalFPP

section HomologyComparison

variable {A B M : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* M] [Abelian M] {ι : Type*} {s : ComplexShape ι}
  {Γ : A ⥤ B} [Γ.Additive] {F F' : B ⥤ M} {L L' : A ⥤ M}
  [F.Additive] [F'.Additive] [L.Additive] [L'.Additive]
  [F.PreservesHomology] [F'.PreservesHomology]
  (I : HomologicalComplex A s) (n : ι)

local notation "K" => Functor.obj (Functor.mapHomologicalComplex Γ s) I

/-- Compare a functor applied to homology with the homology of an isomorphic composite. -/
def homologyComparisonIso {Y : B} (e : Y ≅ (K).homology n) (η : Γ ⋙ F ≅ L) :
    F.obj Y ≅ ((L.mapHomologicalComplex s).obj I).homology n :=
  F.mapIso e ≪≫ (((K).sc n).mapHomologyIso F).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((Functor.mapHomologicalComplexCompIso η s).app I) n

set_option backward.isDefEq.respectTransparency false in
/-- The homology comparison commutes with compatible maps of the functors. -/
theorem homologyComparisonIso_naturality {Y : B} (e : Y ≅ (K).homology n)
    (η : Γ ⋙ F ≅ L) (η' : Γ ⋙ F' ≅ L')
    (u : F' ⟶ F) (v : L' ⟶ L)
    (h : ∀ X, u.app (Γ.obj X) ≫ η.hom.app X = η'.hom.app X ≫ v.app X) :
    u.app Y ≫ (homologyComparisonIso I n e η).hom =
      (homologyComparisonIso I n e η').hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex v s).app I) n := by
  let W := (K).sc n
  let a := (NatTrans.mapHomologicalComplex u s).app (K)
  let b := (NatTrans.mapHomologicalComplex v s).app I
  let E := (Functor.mapHomologicalComplexCompIso η s).app I
  let E' := (Functor.mapHomologicalComplexCompIso η' s).app I
  have h₁ : u.app Y ≫ F.map e.hom = F'.map e.hom ≫ u.app ((K).homology n) :=
    (u.naturality e.hom).symm
  have h₂ : u.app ((K).homology n) ≫ (W.mapHomologyIso F).inv =
      (W.mapHomologyIso F').inv ≫ HomologicalComplex.homologyMap a n := by
    change u.app W.homology ≫ (W.mapHomologyIso F).inv =
      (W.mapHomologyIso F').inv ≫ ShortComplex.homologyMap (W.mapNatTrans u)
    rw [ShortComplex.homologyMap_mapNatTrans, Iso.inv_hom_id_assoc]
  have h₃ : a ≫ E.hom = E'.hom ≫ b :=
    HomologicalComplex.hom_ext _ _ fun j ↦ h (I.X j)
  have h₄ : HomologicalComplex.homologyMap a n ≫ HomologicalComplex.homologyMap E.hom n =
      HomologicalComplex.homologyMap E'.hom n ≫ HomologicalComplex.homologyMap b n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h₃]
  change u.app Y ≫ F.map e.hom ≫ (W.mapHomologyIso F).inv ≫
      HomologicalComplex.homologyMap E.hom n =
    (F'.map e.hom ≫ (W.mapHomologyIso F').inv ≫ HomologicalComplex.homologyMap E'.hom n) ≫
      HomologicalComplex.homologyMap b n
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₄]

end HomologyComparison

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D]

local notation "shape" => ComplexShape.up ℕ

namespace RightDerived

section CoresolutionComparison

variable {X : C} {K : CochainComplex C ℕ} (J : InjectiveResolution X)
  (j : X ⟶ K.X 0) [Mono j] (hj : j ≫ K.d 0 1 = 0)
  (h₀ : (ShortComplex.mk j (K.d 0 1) hj).Exact)
  (hK : ∀ i : ℕ, (ShortComplex.mk (K.d i (i + 1)) (K.d (i + 1) (i + 2))
    (K.d_comp_d i (i + 1) (i + 2))).Exact)

/-- An exact augmented cochain complex admits a comparison morphism to
an injective resolution, with the given map in degree zero of the
augmentation. The terms of the source may be arbitrary objects. -/
def descFromCoresolution : K ⟶ J.cocomplex := by
  letI : Injective (J.cocomplex.X 0) := J.injective 0
  let ι₀ : X ⟶ J.cocomplex.X 0 := J.ι.f 0
  let f₀ : K.X 0 ⟶ J.cocomplex.X 0 := Injective.factorThru ι₀ j
  letI : Injective (J.cocomplex.X 1) := J.injective 1
  have hf₀ : j ≫ f₀ = J.ι.f 0 := Injective.comp_factorThru ι₀ j
  have hz₀ : j ≫ (f₀ ≫ J.cocomplex.d 0 1) = 0 := by
    rw [← Category.assoc, hf₀]
    exact J.ι_f_zero_comp_complex_d
  let f₁ : K.X 1 ⟶ J.cocomplex.X 1 := h₀.descToInjective _ hz₀
  have w₀ : f₀ ≫ J.cocomplex.d 0 1 = K.d 0 1 ≫ f₁ :=
    (h₀.comp_descToInjective _ _).symm
  refine CochainComplex.mkHom _ _ f₀ f₁ w₀ fun i ⟨f, g, w⟩ ↦ ?_
  letI : Injective (J.cocomplex.X (i + 2)) := J.injective (i + 2)
  have hz : K.d i (i + 1) ≫ (g ≫ J.cocomplex.d (i + 1) (i + 2)) = 0 := by
    rw [← Category.assoc, ← w, Category.assoc, J.cocomplex.d_comp_d, Limits.comp_zero]
  exact ⟨(hK i).descToInjective _ hz, ((hK i).comp_descToInjective _ _).symm⟩

theorem descFromCoresolution_zero : j ≫ (descFromCoresolution J j hj h₀ hK).f 0 = J.ι.f 0 := by
  letI : Injective (J.cocomplex.X 0) := J.injective 0
  let ι₀ : X ⟶ J.cocomplex.X 0 := J.ι.f 0
  rw [descFromCoresolution, CochainComplex.mkHom_f_0]
  exact Injective.comp_factorThru ι₀ j

/-- A morphism of injective resolutions which extends the identity in
degree zero of the augmentation is a homotopy equivalence, with that
very morphism as its forward map. -/
def homotopyEquivOfAugmentation {X : C} (I J : InjectiveResolution X)
    (f : I.cocomplex ⟶ J.cocomplex) (hf : I.ι.f 0 ≫ f.f 0 = J.ι.f 0) :
    HomotopyEquiv I.cocomplex J.cocomplex := by
  have h : I.ι ≫ f = (CochainComplex.single₀ C).map (𝟙 X) ≫ J.ι := by
    rw [CategoryTheory.Functor.map_id (CochainComplex.single₀ C), Category.id_comp]
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | zero => exact hf
    | succ i => exact (HomologicalComplex.isZero_single_obj_X shape 0 X _ (by omega)).eq_of_src _ _
  let e := InjectiveResolution.homotopyEquiv I J
  have he : Homotopy f e.hom := InjectiveResolution.descHomotopy (𝟙 X) f e.hom h (by simp [e])
  exact
    { hom := f
      inv := e.inv
      homotopyHomInvId := (he.compRight e.inv).trans e.homotopyHomInvId
      homotopyInvHomId := (he.compLeft e.inv).trans e.homotopyInvHomId }

variable {C' D' : Type*} [Category* C'] [Abelian C'] [Category* D'] [Abelian D']
  {F : C ⥤ D} {F' : C' ⥤ D'} {S : C ⥤ C'} {R : D ⥤ D'}
  [F.Additive] [F'.Additive] [S.Additive] [R.Additive]
  [R.PreservesHomology] [R.ReflectsIsomorphisms]

/-- If a comparison of cochain complexes becomes a homotopy equivalence
after restriction, its image under two commuting functors induces an
isomorphism on homology. The resulting isomorphism lies in the category
before restriction. -/
def homologyIsoOfRestrictedHomotopyEquiv {I K : CochainComplex C ℕ} (f : I ⟶ K)
    (η : F ⋙ R ≅ S ⋙ F')
    (e : HomotopyEquiv ((S.mapHomologicalComplex shape).obj I)
      ((S.mapHomologicalComplex shape).obj K))
    (he : e.hom = (S.mapHomologicalComplex shape).map f) (n : ℕ) :
    ((F.mapHomologicalComplex shape).obj I).homology n ≅
      ((F.mapHomologicalComplex shape).obj K).homology n := by
  let I₀ := (F.mapHomologicalComplex shape).obj I
  let K₀ := (F.mapHomologicalComplex shape).obj K
  let f₀ := (F.mapHomologicalComplex shape).map f
  let φ := HomologicalComplex.homologyMap f₀ n
  let L := Functor.mapHomologicalComplexCompIso η shape
  let eI := homologyComparisonIso I n (Iso.refl (I₀.homology n)) η
  let eK := homologyComparisonIso K n (Iso.refl (K₀.homology n)) η
  let eH := (F'.mapHomotopyEquiv e).toHomologyIso n
  have hf : (R.mapHomologicalComplex shape).map f₀ ≫ (L.app K).hom =
      (L.app I).hom ≫ (F'.mapHomologicalComplex shape).map e.hom := by
    rw [he]
    exact L.hom.naturality f
  have hmap :
      HomologicalComplex.homologyMap ((R.mapHomologicalComplex shape).map f₀) n ≫
        HomologicalComplex.homologyMap (L.app K).hom n =
      HomologicalComplex.homologyMap (L.app I).hom n ≫
        HomologicalComplex.homologyMap ((F'.mapHomologicalComplex shape).map e.hom) n := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun η ↦ HomologicalComplex.homologyMap η n) hf
  have hφ : R.map φ ≫ eK.hom = eI.hom ≫ eH.hom := by
    have h := ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor D shape n).map f₀) R
    change R.map φ ≫ ((K₀.sc n).mapHomologyIso R).inv =
      ((I₀.sc n).mapHomologyIso R).inv ≫
        HomologicalComplex.homologyMap ((R.mapHomologicalComplex shape).map f₀) n at h
    change R.map φ ≫
        (R.map (𝟙 (K₀.homology n)) ≫ ((K₀.sc n).mapHomologyIso R).inv ≫
          HomologicalComplex.homologyMap (L.app K).hom n) =
      (R.map (𝟙 (I₀.homology n)) ≫ ((I₀.sc n).mapHomologyIso R).inv ≫
        HomologicalComplex.homologyMap (L.app I).hom n) ≫
          HomologicalComplex.homologyMap ((F'.mapHomologicalComplex shape).map e.hom) n
    have hIdI := R.map_id (I₀.homology n)
    have hIdK := R.map_id (K₀.homology n)
    rw [hIdI, hIdK, Category.id_comp, Category.id_comp, Category.assoc, reassoc_of% h, hmap]
  have hiso : R.map φ = (eI ≪≫ eH ≪≫ eK.symm).hom := by
    apply (cancel_mono eK.hom).mp
    rw [hφ]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  haveI : IsIso (R.map φ) := by rw [hiso]; infer_instance
  letI := isIso_of_reflects_iso φ R
  exact asIso φ

end CoresolutionComparison

section Comparison

universe v₃ v₄ u₃ u₄

variable {C' : Type u₃} {D' : Type u₄} [Category.{v₃} C'] [Category.{v₄} D']
  [Abelian C'] [Abelian D']
  (F : C ⥤ D) (A : D ⥤ D') (B : C ⥤ C') {F' : C' ⥤ D'}
  [F.Additive] [A.Additive] [B.Additive] [F'.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [B.PreservesInjectiveObjects]

/-- An exact functor preserving injectives sends an injective resolution to an
injective resolution of its image. -/
def mapInjectiveResolution {X : C} (I : InjectiveResolution X) :
    InjectiveResolution (B.obj X) where
  cocomplex := (B.mapHomologicalComplex shape).obj I.cocomplex
  injective := fun n ↦ Functor.PreservesInjectiveObjects.injective_obj (F := B) (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex B shape 0).inv.app X ≫
    (B.mapHomologicalComplex shape).map I.ι

@[simp]
theorem mapInjectiveResolution_ι_zero {X : C} (I : InjectiveResolution X) :
    (mapInjectiveResolution B I).ι.f 0 = B.map (I.ι.f 0) := by
  change ((HomologicalComplex.singleMapHomologicalComplex B shape 0).inv.app X).f 0 ≫
    B.map (I.ι.f 0) = _
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change (𝟙 (B.obj X) ≫ B.map (𝟙 X)) ≫ B.map (I.ι.f 0) = _
  simp

private theorem mapInjectiveResolution_commutes {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) :
    (mapInjectiveResolution B I).ι ≫ (B.mapHomologicalComplex shape).map φ =
      (CochainComplex.single₀ C').map (B.map f) ≫ (mapInjectiveResolution B J).ι := by
  let e := HomologicalComplex.singleMapHomologicalComplex B shape 0
  let Bc := B.mapHomologicalComplex shape
  have he : (CochainComplex.single₀ C').map (B.map f) ≫ e.inv.app Y =
      e.inv.app X ≫ Bc.map ((CochainComplex.single₀ C).map f) := e.inv.naturality f
  change (e.inv.app X ≫ Bc.map I.ι) ≫ Bc.map φ =
    (CochainComplex.single₀ C').map (B.map f) ≫ e.inv.app Y ≫ Bc.map J.ι
  rw [Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp, ← Category.assoc, ← he,
    Category.assoc]

variable [EnoughInjectives C] [EnoughInjectives C'] (η : F ⋙ A ≅ B ⋙ F') (n : ℕ)

/-- The comparison of right derived functors obtained from a comparison before
derivation, evaluated on a prescribed injective resolution. -/
def projectionIsoObj {X : C} (I : InjectiveResolution X) :
    A.obj ((F.rightDerived n).obj X) ≅ (F'.rightDerived n).obj (B.obj X) :=
  A.mapIso (I.isoRightDerivedObj F n) ≪≫
    ((((F.mapHomologicalComplex shape).obj I.cocomplex).sc n).mapHomologyIso A).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((Functor.mapHomologicalComplexCompIso η shape).app I.cocomplex) n ≪≫
    ((mapInjectiveResolution B I).isoRightDerivedObj F' n).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectionIsoObj_naturality {X Y : C} (f : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    A.map ((F.rightDerived n).map f) ≫ (projectionIsoObj F A B η n J).hom =
      (projectionIsoObj F A B η n I).hom ≫ (F'.rightDerived n).map (B.map f) := by
  let Fc := F.mapHomologicalComplex shape
  let Bc := B.mapHomologicalComplex shape
  let F'c := F'.mapHomologicalComplex shape
  let HD := HomologicalComplex.homologyFunctor D shape n
  let HD' := HomologicalComplex.homologyFunctor D' shape n
  let E := Functor.mapHomologicalComplexCompIso η shape
  let I₀ := mapInjectiveResolution B I
  let J₀ := mapInjectiveResolution B J
  let φ := InjectiveResolution.desc f J I
  have hφ := InjectiveResolution.desc_commutes f J I
  have hφ₀ := mapInjectiveResolution_commutes B f I J φ hφ
  have hz : I₀.ι.f 0 ≫ (Bc.map φ).f 0 = B.map f ≫ J₀.ι.f 0 := by
    calc
      _ = ((CochainComplex.single₀ C').map (B.map f)).f 0 ≫ J₀.ι.f 0 :=
        HomologicalComplex.congr_hom hφ₀ 0
      _ = _ := by rw [CochainComplex.single₀_map_f_zero]
  have hI := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ
    (InjectiveResolution.desc_commutes_zero f J I) F n
  have hJ := InjectiveResolution.isoRightDerivedObj_inv_naturality (B.map f)
    I₀ J₀ (Bc.map φ) hz F' n
  have hA := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor D shape n).map (Fc.map φ)) A
  change A.map (HD.map (Fc.map φ)) ≫ (((Fc.obj J.cocomplex).sc n).mapHomologyIso A).inv =
    (((Fc.obj I.cocomplex).sc n).mapHomologyIso A).inv ≫
      HD'.map ((A.mapHomologicalComplex shape).map (Fc.map φ)) at hA
  have hE := congrArg (fun k ↦ HD'.map k) (E.hom.naturality φ)
  simp only [Functor.map_comp, Functor.comp_map] at hE
  change HD'.map ((A.mapHomologicalComplex shape).map (Fc.map φ)) ≫ HD'.map (E.hom.app J.cocomplex) =
    HD'.map (E.hom.app I.cocomplex) ≫ HD'.map (F'c.map (Bc.map φ)) at hE
  simp only [Functor.comp_map] at hI hJ
  change A.map ((F.rightDerived n).map f) ≫ A.map (J.isoRightDerivedObj F n).hom ≫
      (((Fc.obj J.cocomplex).sc n).mapHomologyIso A).inv ≫
      HD'.map (E.hom.app J.cocomplex) ≫ (J₀.isoRightDerivedObj F' n).inv =
    (A.map (I.isoRightDerivedObj F n).hom ≫
      (((Fc.obj I.cocomplex).sc n).mapHomologyIso A).inv ≫
      HD'.map (E.hom.app I.cocomplex) ≫ (I₀.isoRightDerivedObj F' n).inv) ≫
      (F'.rightDerived n).map (B.map f)
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc A, hI, Functor.map_comp, Category.assoc,
    (reassoc_of% hA), (reassoc_of% hE), hJ]

/-- If an additive functor commutes with two exact functors, the same comparison
holds for right derived functors when the source exact functor preserves injectives. -/
def projectionIso : F.rightDerived n ⋙ A ≅ B ⋙ F'.rightDerived n :=
  NatIso.ofComponents (fun X ↦ projectionIsoObj F A B η n (InjectiveResolution.of X))
    (fun f ↦ projectionIsoObj_naturality F A B η n f _ _)

end Comparison

section ComparisonAfterRestriction

variable {C₀ D₀ C' D' : Type*}
  [Category* C₀] [Abelian C₀] [Category* D₀] [Abelian D₀]
  [Category* C'] [Abelian C'] [Category* D'] [Abelian D']
  {F₀ : C₀ ⥤ D₀} {F : C ⥤ D} {F' : C' ⥤ D'}
  (A : D₀ ⥤ D) (B : C₀ ⥤ C) (R : D ⥤ D') (S : C ⥤ C')
  [F₀.Additive] [F.Additive] [F'.Additive] [A.Additive] [B.Additive] [S.Additive] [R.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [S.PreservesHomology] [R.PreservesHomology]
  [B.PreservesMonomorphisms] [S.PreservesInjectiveObjects] [(B ⋙ S).PreservesInjectiveObjects]
  [R.ReflectsIsomorphisms] [EnoughInjectives C₀] [EnoughInjectives C]

private def compareMappedCoresolutionWithAugmentation {X : C₀} (I : InjectiveResolution X)
    (J : InjectiveResolution (B.obj X)) :
    { φ : (B.mapHomologicalComplex shape).obj I.cocomplex ⟶ J.cocomplex //
      B.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0 } := by
  let K := (B.mapHomologicalComplex shape).obj I.cocomplex
  let ι₀ : X ⟶ I.cocomplex.X 0 := I.ι.f 0
  letI : Mono ι₀ := inferInstanceAs (Mono (I.ι.f 0))
  let j : B.obj X ⟶ K.X 0 := B.map ι₀
  have hj : j ≫ K.d 0 1 = 0 := by
    change B.map (I.ι.f 0) ≫ B.map (I.cocomplex.d 0 1) = 0
    rw [← B.map_comp, I.ι_f_zero_comp_complex_d, B.map_zero]
  have h₀ : (ShortComplex.mk j (K.d 0 1) hj).Exact :=
    I.exact₀.map B
  have hK (i : ℕ) : (ShortComplex.mk (K.d i (i + 1)) (K.d (i + 1) (i + 2))
      (K.d_comp_d i (i + 1) (i + 2))).Exact := (I.exact_succ i).map B
  letI : Mono j := B.map_mono ι₀
  exact ⟨descFromCoresolution J j hj h₀ hK, descFromCoresolution_zero J j hj h₀ hK⟩

private def compareMappedCoresolution {X : C₀} (I : InjectiveResolution X)
    (J : InjectiveResolution (B.obj X)) :
    (B.mapHomologicalComplex shape).obj I.cocomplex ⟶ J.cocomplex :=
  (compareMappedCoresolutionWithAugmentation B I J).val

@[reassoc]
private theorem compareMappedCoresolution_zero {X : C₀} (I : InjectiveResolution X)
    (J : InjectiveResolution (B.obj X)) :
    B.map (I.ι.f 0) ≫ (compareMappedCoresolution B I J).f 0 = J.ι.f 0 :=
  (compareMappedCoresolutionWithAugmentation B I J).property

/-- A comparison with an exact functor passes to derived functors if
its source preserves injectives after an exact restriction which
commutes with the right adjoint. Reflection of isomorphisms on the
target ensures that the comparison retains the original action. -/
def projectionIsoObjAfterRestriction {X : C₀} (I : InjectiveResolution X)
    (J : InjectiveResolution (B.obj X)) (η : F₀ ⋙ A ≅ B ⋙ F) (ξ : F ⋙ R ≅ S ⋙ F')
    (n : ℕ) : A.obj ((F₀.rightDerived n).obj X) ≅ (F.rightDerived n).obj (B.obj X) := by
  let f := compareMappedCoresolution B I J
  letI : (B ⋙ S).PreservesHomology := preservesHomology_comp B S
  let Ir := mapInjectiveResolution (B ⋙ S) I
  let Jr := mapInjectiveResolution S J
  let fr : Ir.cocomplex ⟶ Jr.cocomplex := (S.mapHomologicalComplex shape).map f
  have hfr : Ir.ι.f 0 ≫ fr.f 0 = Jr.ι.f 0 := by
    simp only [Ir, Jr, mapInjectiveResolution_ι_zero, Functor.comp_map]
    change S.map (B.map (I.ι.f 0)) ≫ S.map (f.f 0) = S.map (J.ι.f 0)
    rw [← S.map_comp, compareMappedCoresolution_zero]
  let eqr := homotopyEquivOfAugmentation Ir Jr fr hfr
  have heqr : eqr.hom = (S.mapHomologicalComplex shape).map f := by
    rfl
  let comparison := homologyIsoOfRestrictedHomotopyEquiv f ξ eqr heqr n
  exact homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj F₀ n) η ≪≫
    comparison ≪≫ (J.isoRightDerivedObj F n).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectionIsoObjAfterRestriction_naturality [R.Faithful]
    (η : F₀ ⋙ A ≅ B ⋙ F) (ξ : F ⋙ R ≅ S ⋙ F') (n : ℕ)
    {X Y : C₀} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (I' : InjectiveResolution (B.obj X)) (J' : InjectiveResolution (B.obj Y)) :
    A.map ((F₀.rightDerived n).map f) ≫ (projectionIsoObjAfterRestriction A B R S J J' η ξ n).hom =
      (projectionIsoObjAfterRestriction A B R S I I' η ξ n).hom ≫ (F.rightDerived n).map (B.map f) := by
  let Bc := B.mapHomologicalComplex shape
  let Fc := F.mapHomologicalComplex shape
  let Sc := S.mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor D shape n
  let φ := InjectiveResolution.desc f J I
  let φ' := InjectiveResolution.desc (B.map f) J' I'
  let u := compareMappedCoresolution B I I'
  let v := compareMappedCoresolution B J J'
  letI : (B ⋙ S).PreservesHomology := preservesHomology_comp B S
  let Ir := mapInjectiveResolution (B ⋙ S) I
  let Jr := mapInjectiveResolution S J'
  have haug (t : Ir.cocomplex ⟶ Jr.cocomplex)
      (ht : Ir.ι.f 0 ≫ t.f 0 = (B ⋙ S).map f ≫ Jr.ι.f 0) :
      Ir.ι ≫ t = (CochainComplex.single₀ C').map ((B ⋙ S).map f) ≫ Jr.ι := by
    apply HomologicalComplex.hom_ext
    intro i
    cases i with
    | zero => simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using ht
    | succ i => exact (HomologicalComplex.isZero_single_obj_X shape 0 _ _ (by omega)).eq_of_src _ _
  have hleft : Ir.ι.f 0 ≫ (Sc.map (Bc.map φ ≫ v)).f 0 = (B ⋙ S).map f ≫ Jr.ι.f 0 := by
    simp only [Ir, Jr, mapInjectiveResolution_ι_zero, Functor.comp_map]
    change S.map (B.map (I.ι.f 0)) ≫ S.map (B.map (φ.f 0) ≫ v.f 0) =
      S.map (B.map f) ≫ S.map (J'.ι.f 0)
    rw [← Functor.map_comp S, ← Functor.map_comp S, ← Category.assoc, ← Functor.map_comp B,
      InjectiveResolution.desc_commutes_zero, Functor.map_comp B, Category.assoc,
      compareMappedCoresolution_zero]
  have hright : Ir.ι.f 0 ≫ (Sc.map (u ≫ φ')).f 0 = (B ⋙ S).map f ≫ Jr.ι.f 0 := by
    simp only [Ir, Jr, mapInjectiveResolution_ι_zero, Functor.comp_map]
    change S.map (B.map (I.ι.f 0)) ≫ S.map (u.f 0 ≫ φ'.f 0) =
      S.map (B.map f) ≫ S.map (J'.ι.f 0)
    rw [← Functor.map_comp S, ← Functor.map_comp S, ← Category.assoc,
      compareMappedCoresolution_zero, InjectiveResolution.desc_commutes_zero]
  let ht := InjectiveResolution.descHomotopy ((B ⋙ S).map f) (Sc.map (Bc.map φ ≫ v))
    (Sc.map (u ≫ φ')) (haug _ hleft) (haug _ hright)
  let e₁ := homologyComparisonIso ((Bc.obj I.cocomplex)) n (Iso.refl _) ξ
  let e₂ := homologyComparisonIso J'.cocomplex n (Iso.refl _) ξ
  have hR (g : Bc.obj I.cocomplex ⟶ J'.cocomplex) :
      R.map (H.map (Fc.map g)) ≫ e₂.hom =
        e₁.hom ≫ HomologicalComplex.homologyMap ((F'.mapHomologicalComplex shape).map (Sc.map g)) n := by
    let α := Functor.mapHomologicalComplexCompIso ξ shape
    have h := ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor D shape n).map (Fc.map g)) R
    have hα := congrArg (fun z ↦ HomologicalComplex.homologyMap z n) (α.hom.naturality g)
    simp only [Functor.comp_map, HomologicalComplex.homologyMap_comp] at hα
    change R.map (H.map (Fc.map g)) ≫ _ = _ ≫
      HomologicalComplex.homologyMap ((R.mapHomologicalComplex shape).map (Fc.map g)) n at h
    change HomologicalComplex.homologyMap ((R.mapHomologicalComplex shape).map (Fc.map g)) n ≫
        HomologicalComplex.homologyMap (α.hom.app J'.cocomplex) n =
      HomologicalComplex.homologyMap (α.hom.app (Bc.obj I.cocomplex)) n ≫
        HomologicalComplex.homologyMap ((F'.mapHomologicalComplex shape).map (Sc.map g)) n at hα
    simp only [e₁, e₂, homologyComparisonIso, Iso.trans_hom, Iso.refl_hom, Functor.mapIso_hom,
      Iso.symm_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
    rw [reassoc_of% h]
    change (((Fc.obj (Bc.obj I.cocomplex)).sc n).mapHomologyIso R).inv ≫ _ ≫
      HomologicalComplex.homologyMap (α.hom.app J'.cocomplex) n =
        (((Fc.obj (Bc.obj I.cocomplex)).sc n).mapHomologyIso R).inv ≫
          HomologicalComplex.homologyMap (α.hom.app (Bc.obj I.cocomplex)) n ≫ _
    rw [hα]
  have hc : H.map (Fc.map (Bc.map φ ≫ v)) = H.map (Fc.map (u ≫ φ')) := by
    apply R.map_injective
    apply (cancel_mono e₂.hom).mp
    rw [hR, hR, (F'.mapHomotopy ht).homologyMap_eq n]
  simp only [Functor.map_comp] at hc
  let α := Functor.mapHomologicalComplexCompIso η shape
  let E (W : C₀) (K : InjectiveResolution W) :=
    homologyComparisonIso K.cocomplex n (K.isoRightDerivedObj F₀ n) η
  have hE : A.map ((F₀.rightDerived n).map f) ≫ (E Y J).hom =
      (E X I).hom ≫ H.map (Fc.map (Bc.map φ)) := by
    let F₀c := F₀.mapHomologicalComplex shape
    have h₀ := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ
      (InjectiveResolution.desc_commutes_zero f J I) F₀ n
    have h₁ := ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor D₀ shape n).map (F₀c.map φ)) A
    change A.map (HomologicalComplex.homologyMap (F₀c.map φ) n) ≫ _ = _ ≫
      HomologicalComplex.homologyMap ((A.mapHomologicalComplex shape).map (F₀c.map φ)) n at h₁
    have h₂ := congrArg H.map (α.hom.naturality φ)
    simp only [Functor.comp_map, Functor.map_comp] at h₂
    simp only [E, homologyComparisonIso, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
      Category.assoc]
    rw [← Functor.map_comp_assoc A, h₀, Functor.map_comp, Category.assoc]
    simp only [CategoryTheory.Functor.comp_map]
    erw [reassoc_of% h₁, h₂]
    rfl
  have h' := InjectiveResolution.isoRightDerivedObj_inv_naturality (B.map f) I' J' φ'
    (InjectiveResolution.desc_commutes_zero (B.map f) J' I') F n
  change A.map ((F₀.rightDerived n).map f) ≫
      ((E Y J).hom ≫ H.map (Fc.map v) ≫ (J'.isoRightDerivedObj F n).inv) =
    ((E X I).hom ≫ H.map (Fc.map u) ≫ (I'.isoRightDerivedObj F n).inv) ≫
      (F.rightDerived n).map (B.map f)
  simp only [Category.assoc]
  rw [reassoc_of% hE, h', ← Category.assoc (H.map (Fc.map (Bc.map φ))), hc, Category.assoc]
  rfl

/-- Naturality follows because the two maps of resolutions that extend
an inducing morphism become homotopic after restriction. -/
def projectionIsoAfterRestriction [R.Faithful]
    (η : F₀ ⋙ A ≅ B ⋙ F) (ξ : F ⋙ R ≅ S ⋙ F') (n : ℕ) :
    F₀.rightDerived n ⋙ A ≅ B ⋙ F.rightDerived n :=
  NatIso.ofComponents (fun X ↦ projectionIsoObjAfterRestriction A B R S
    (InjectiveResolution.of X) (InjectiveResolution.of (B.obj X)) η ξ n)
    (fun f ↦ projectionIsoObjAfterRestriction_naturality A B R S η ξ n f _ _ _ _)

end ComparisonAfterRestriction

section AdjointComparison

universe v₃ v₄ u₃ u₄

variable {C' : Type u₃} {D' : Type u₄} [Category.{v₃} C'] [Category.{v₄} D']
  [Abelian C'] [Abelian D'] [EnoughInjectives C] [EnoughInjectives C']

/-- Suppose that two restriction functors commute with adjoining a
fixed compact factor. The two right adjoints then commute with taking
its multiplicity. If the multiplicity functors are exact and adjoining
the compact factor preserves monomorphisms, this comparison holds in
each right derived degree. -/
def projectionIsoOfLeftAdjoints
    {L : D ⥤ C} {L' : D' ⥤ C'} {F : C ⥤ D} {F' : C' ⥤ D'}
    {T : D ⥤ D'} {S : C ⥤ C'} {A : D' ⥤ D} {B : C' ⥤ C}
    [F.Additive] [F'.Additive] [A.Additive] [B.Additive]
    [A.PreservesHomology] [B.PreservesHomology] [S.PreservesMonomorphisms]
    (a : L ⊣ F) (a' : L' ⊣ F') (adjT : T ⊣ A) (adjS : S ⊣ B)
    (e : T ⋙ L' ≅ L ⋙ S) (n : ℕ) :
    F'.rightDerived n ⋙ A ≅ B ⋙ F.rightDerived n := by
  letI : B.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adjS
  let η : F' ⋙ A ≅ B ⋙ F :=
    Adjunction.rightAdjointUniq ((adjT.comp a').ofNatIsoLeft e) (a.comp adjS)
  exact projectionIso F' A B η n

end AdjointComparison

variable (F : C ⥤ D) (A : D ⥤ D) (B : C ⥤ C)
  [F.Additive] [A.Additive] [B.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [B.PreservesInjectiveObjects]
  [EnoughInjectives C] (η : F ⋙ A ≅ B ⋙ F) (n : ℕ)

/-- Applying the identity functor induces the identity map on homology. -/
theorem mapHomologyIso_id_hom (S : ShortComplex D) :
    (S.mapHomologyIso (𝟭 D)).hom = 𝟙 S.homology := by
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq]
  let e : ShortComplex.LeftHomologyMapData (𝟙 S) (h.map (𝟭 D)) h :=
    { φK := 𝟙 h.K
      φH := 𝟙 h.H
      commi := (Category.id_comp h.i).trans (Category.comp_id h.i).symm
      commf' := (Category.comp_id _).trans
        ((h.map_f' (𝟭 D)).trans (Category.id_comp h.f').symm)
      commπ := (Category.comp_id h.π).trans (Category.id_comp h.π).symm }
  have he := e.homologyMap_eq
  rw [ShortComplex.homologyMap_id] at he
  exact (he.trans (congrArg
    (fun t : h.H ⟶ S.homology ↦ (h.map (𝟭 D)).homologyIso.hom ≫ t)
    (Category.id_comp h.homologyIso.inv))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The derived comparison commutes with a natural map into the coefficient
functor whenever the ordinary comparison does. -/
theorem projectionIsoObj_app_compatibility (μ : 𝟭 D ⟶ A) (ν : 𝟭 C ⟶ B)
    (h : ∀ X, μ.app (F.obj X) ≫ η.hom.app X = F.map (ν.app X))
    {X : C} (I : InjectiveResolution X) :
    μ.app ((F.rightDerived n).obj X) ≫ (projectionIsoObj F A B η n I).hom =
      (F.rightDerived n).map (ν.app X) := by
  let Fc := F.mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor D shape n
  let K := Fc.obj I.cocomplex
  let J := mapInjectiveResolution B I
  let E := Functor.mapHomologicalComplexCompIso η shape
  let νc : I.cocomplex ⟶ J.cocomplex :=
    { f := fun i ↦ ν.app (I.cocomplex.X i)
      comm' := fun i j _ ↦ (ν.naturality (I.cocomplex.d i j)).symm }
  have hνzero : I.ι.f 0 ≫ νc.f 0 = ν.app X ≫ J.ι.f 0 := by
    simpa [J, mapInjectiveResolution, νc] using (ν.naturality (I.ι.f 0))
  let μc : K ⟶ (A.mapHomologicalComplex shape).obj K :=
    { f := fun i ↦ μ.app (K.X i)
      comm' := fun i j _ ↦ (μ.naturality (K.d i j)).symm }
  have hc : μc ≫ E.hom.app I.cocomplex = Fc.map νc := by
    ext i
    exact h (I.cocomplex.X i)
  have hμH := ShortComplex.homologyMap_mapNatTrans (K.sc n) μ
  rw [mapHomologyIso_id_hom] at hμH
  have hμH' : μ.app (H.obj K) ≫ ((K.sc n).mapHomologyIso A).inv = H.map μc :=
    (hμH.trans (Category.id_comp (μ.app (K.sc n).homology ≫ ((K.sc n).mapHomologyIso A).inv))).symm
  have hμ := μ.naturality (I.isoRightDerivedObj F n).hom
  change (I.isoRightDerivedObj F n).hom ≫ μ.app (H.obj K) =
    μ.app ((F.rightDerived n).obj X) ≫ A.map (I.isoRightDerivedObj F n).hom at hμ
  have hI := InjectiveResolution.isoRightDerivedObj_hom_naturality (ν.app X) I J νc hνzero F n
  change (F.rightDerived n).map (ν.app X) ≫ (J.isoRightDerivedObj F n).hom =
    (I.isoRightDerivedObj F n).hom ≫ H.map (Fc.map νc) at hI
  rw [← cancel_mono (J.isoRightDerivedObj F n).hom]
  change (μ.app ((F.rightDerived n).obj X) ≫ A.map (I.isoRightDerivedObj F n).hom ≫
    ((K.sc n).mapHomologyIso A).inv ≫ H.map (E.hom.app I.cocomplex) ≫
    (J.isoRightDerivedObj F n).inv) ≫ (J.isoRightDerivedObj F n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← (reassoc_of% hμ), (reassoc_of% hμH'), ← H.map_comp, hc, hI]

end RightDerived

end ClassicalFPP
