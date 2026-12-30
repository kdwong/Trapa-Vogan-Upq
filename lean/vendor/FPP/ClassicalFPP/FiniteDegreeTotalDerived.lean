import ClassicalFPP.InjectiveDerivedFunctor
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.CategoryTheory.Abelian.RightDerived

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory HomologicalComplex

namespace ClassicalFPP.RightDerived

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

local notation "e" => ComplexShape.embeddingUpNat
local notation:max "Homℤ" C:arg => HomologicalComplex.homologyFunctor C (.up ℤ)
local notation:max "H" C:arg => DerivedCategory.Plus.homologyFunctor C
local notation:max "S" C:arg => DerivedCategory.Plus.singleFunctor C

variable (F : C ⥤ D) [F.Additive]

private def mapExtendCochainXIso (K : CochainComplex C ℕ) (n : ℤ) :
    F.obj ((K.extend e).X n) ≅ (((F.mapHomologicalComplex (.up ℕ)).obj K).extend e).X n := by
  classical
  let L := (F.mapHomologicalComplex (.up ℕ)).obj K
  exact if h : ∃ i, (e).f i = n then
    F.mapIso (K.extendXIso e h.choose_spec) ≪≫ (L.extendXIso e h.choose_spec).symm
  else (F.map_isZero (K.isZero_extend_X e n (fun i hi ↦ h ⟨i, hi⟩))).iso
    (L.isZero_extend_X e n (fun i hi ↦ h ⟨i, hi⟩))

private theorem mapExtendCochainXIso_hom (K : CochainComplex C ℕ)
    (i : ℕ) (n : ℤ) (hi : (e).f i = n) :
    (mapExtendCochainXIso F K n).hom =
      F.map (K.extendXIso e hi).hom ≫
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso e hi).inv := by
  classical
  unfold mapExtendCochainXIso
  dsimp only
  split
  · rename_i h
    have he : h.choose = i := (e).injective_f (h.choose_spec.trans hi.symm)
    subst i
    rfl
  · rename_i h
    exact (h ⟨i, hi⟩).elim

/-- An additive functor commutes with extension of a cochain complex
by zero from nonnegative degrees to all integer degrees. -/
private def mapExtendCochainIso (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend e) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj K).extend e := by
  classical
  let L := (F.mapHomologicalComplex (.up ℕ)).obj K
  let E := mapExtendCochainXIso F K
  refine Hom.isoOfComponents E ?_
  intro n m _
  change (E n).hom ≫ (L.extend e).d n m = F.map ((K.extend e).d n m) ≫ (E m).hom
  by_cases hn : ∃ i, (e).f i = n
  · by_cases hm : ∃ j, (e).f j = m
    · obtain ⟨i, rfl⟩ := hn
      obtain ⟨j, rfl⟩ := hm
      rw [mapExtendCochainXIso_hom F K i _ rfl, mapExtendCochainXIso_hom F K j _ rfl,
        K.extend_d_eq e rfl rfl, L.extend_d_eq e rfl rfl]
      simp only [L, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.map_inv_hom_id_assoc] <;> rfl
    · exact (L.isZero_extend_X e m (fun i hi ↦ hm ⟨i, hi⟩)).eq_of_tgt _ _
  · exact (F.map_isZero (K.isZero_extend_X e n (fun i hi ↦ hn ⟨i, hi⟩))).eq_of_src _ _

private theorem mapExtendCochainIso_hom_naturality
    {K L : CochainComplex C ℕ} (f : K ⟶ L) :
    (F.mapHomologicalComplex (.up ℤ)).map (extendMap f e) ≫ (mapExtendCochainIso F L).hom =
      (mapExtendCochainIso F K).hom ≫ extendMap ((F.mapHomologicalComplex (.up ℕ)).map f) e := by
  apply HomologicalComplex.hom_ext
  intro n
  change F.map ((extendMap f e).f n) ≫ (mapExtendCochainXIso F L n).hom =
    (mapExtendCochainXIso F K n).hom ≫ (extendMap ((F.mapHomologicalComplex (.up ℕ)).map f) e).f n
  by_cases hn : ∃ i, (e).f i = n
  · obtain ⟨i, hi⟩ := hn
    rw [extendMap_f f e hi, extendMap_f _ e hi, mapExtendCochainXIso_hom F K i n hi,
      mapExtendCochainXIso_hom F L i n hi]
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.map_inv_hom_id_assoc] <;> rfl
  · exact (F.map_isZero (K.isZero_extend_X e n (fun i hi ↦ hn ⟨i, hi⟩))).eq_of_src _ _

private abbrev extendInjectiveResolution {X : C} (I : InjectiveResolution X) :
    CochainComplex.Plus (InjectiveObject C) :=
  let K := I.cocomplex.extend e
  letI (n : ℕ) : Injective (I.cocomplex.X n) := I.injective n
  let K' := HomologicalComplex.liftObjectProperty (isInjective C) K
    (fun n ↦ inferInstanceAs (Injective (K.X n)))
  ⟨K', 0, by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact inferInstanceAs (CochainComplex.IsStrictlyGE K 0)⟩

private def singleComplexPlus : C ⥤ CochainComplex.Plus C where
  obj X := ⟨(CochainComplex.singleFunctor C 0).obj X, 0, inferInstance⟩
  map f := ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)
  map_id X := by
    apply (CochainComplex.Plus.ι C).map_injective
    exact (CochainComplex.singleFunctor C 0).map_id X
  map_comp f g := by
    apply (CochainComplex.Plus.ι C).map_injective
    exact (CochainComplex.singleFunctor C 0).map_comp f g

private def singlePlusQuotientIso : S C 0 ≅ singleComplexPlus ⋙ Plus.Q := by
  let α := Plus.singleFunctorιIso C 0 ≪≫ singleFunctorIsoCompQ C 0 ≪≫
    Functor.isoWhiskerLeft (CochainComplex.singleFunctor C 0) (quotientCompQhIso C).symm
  refine NatIso.ofComponents (fun X ↦ Plus.ι.preimageIso (α.app X)) ?_
  intro X Y f
  apply Plus.ι.map_injective
  simp only [Functor.map_comp, Functor.comp_map, Functor.preimageIso_hom, Functor.map_preimage]
  exact α.hom.naturality f

private def extendInjectiveResolutionMap {X Y : C} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} (f : I.cocomplex ⟶ J.cocomplex) :
    extendInjectiveResolution I ⟶ extendInjectiveResolution J :=
  ObjectProperty.homMk
    { f := fun n ↦ ObjectProperty.homMk ((extendMap f e).f n)
      comm' := fun i j hij ↦ by
        apply (InjectiveObject.ι C).map_injective
        exact (extendMap f e).comm' i j hij }

private theorem map_extendInjectiveResolutionMap {X Y : C} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} (f : I.cocomplex ⟶ J.cocomplex) :
    ((InjectiveObject.ι C).mapCochainComplexPlus.map (extendInjectiveResolutionMap f)).hom =
      extendMap f e := by
  ext n
  rfl

private def resolutionAugmentation {X : C} (I : InjectiveResolution X) :
    singleComplexPlus.obj X ⟶
      (InjectiveObject.ι C).mapCochainComplexPlus.obj (extendInjectiveResolution I) :=
  ObjectProperty.homMk ((extendSingleIso e X 0 0 rfl).inv ≫ extendMap I.ι e)

private theorem resolutionAugmentation_naturality {X Y : C}
    (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    singleComplexPlus.map f ≫ resolutionAugmentation J = resolutionAugmentation I ≫
      (InjectiveObject.ι C).mapCochainComplexPlus.map
        (extendInjectiveResolutionMap (InjectiveResolution.desc f J I)) := by
  have hsingle :
      (CochainComplex.singleFunctor C 0).map f ≫ (extendSingleIso e Y 0 0 rfl).inv =
        (extendSingleIso e X 0 0 rfl).inv ≫ extendMap ((CochainComplex.single₀ C).map f) e := by
    ext n
    by_cases hn : n = 0
    · subst n
      change ((single C (.up ℤ) 0).map f ≫ (extendSingleIso e Y 0 0 rfl).inv).f 0 =
        ((extendSingleIso e X 0 0 rfl).inv ≫ extendMap ((single C (.up ℕ) 0).map f) e).f 0
      have he : (e).f (0 : ℕ) = (0 : ℤ) := rfl
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, extendMap_f _ e he]
      simp only [extendSingleIso_inv_f,
        HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
    · exact (isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _
  apply (CochainComplex.Plus.ι C).map_injective
  change (CochainComplex.singleFunctor C 0).map f ≫
      ((extendSingleIso e Y 0 0 rfl).inv ≫ extendMap J.ι e) =
    ((extendSingleIso e X 0 0 rfl).inv ≫ extendMap I.ι e) ≫
      ((InjectiveObject.ι C).mapCochainComplexPlus.map
        (extendInjectiveResolutionMap (InjectiveResolution.desc f J I))).hom
  rw [map_extendInjectiveResolutionMap, ← Category.assoc, hsingle]
  simp only [Category.assoc, ← extendMap_comp, InjectiveResolution.desc_commutes]

private def injectivePlusComputesDerived :
    ((InjectiveObject.ι C).mapCochainComplexPlus ⋙ Plus.Q) ⋙ F.rightDerivedFunctorPlus ≅
      (InjectiveObject.ι C).mapCochainComplexPlus ⋙ F.mapCochainComplexPlus ⋙ Plus.Q := by
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  let T := I ⋙ HomotopyCategory.Plus.quotient C
  let η := whiskerLeft T F.rightDerivedFunctorPlusUnit
  letI (K : CochainComplex.Plus (InjectiveObject C)) : IsIso (η.app K) :=
    inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient C).obj (I.obj K))))
  letI : IsIso η := NatIso.isIso_of_isIso_app _
  let α := F.mapHomotopyCategoryFactors (.up ℤ)
  let β : T ⋙ (F.mapHomotopyCategoryPlus ⋙ Plus.Qh) ≅ I ⋙ F.mapCochainComplexPlus ⋙ Plus.Q := by
    refine NatIso.ofComponents (fun K ↦ Plus.ι.preimageIso
      (DerivedCategory.Qh.mapIso (α.app (I.obj K).obj))) ?_
    intro K L f
    apply Plus.ι.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Functor.preimageIso_hom, Functor.map_preimage, Functor.mapIso_hom]
    let g := (I.map f).hom
    change DerivedCategory.Qh.map
        ((HomotopyCategory.quotient C (.up ℤ) ⋙ F.mapHomotopyCategory (.up ℤ)).map g) ≫
        DerivedCategory.Qh.map (α.hom.app (I.obj L).obj) =
      DerivedCategory.Qh.map (α.hom.app (I.obj K).obj) ≫
        DerivedCategory.Qh.map
          ((F.mapHomologicalComplex (.up ℤ) ⋙ HomotopyCategory.quotient D (.up ℤ)).map g)
    simpa only [Functor.map_comp] using
      congrArg (fun v ↦ DerivedCategory.Qh.map v) (α.hom.naturality g)
  exact (asIso η).symm ≪≫ β

private def homologyOfPlusComplexIso (K : CochainComplex.Plus D) (n : ℤ) :
    (H D n).obj (Plus.Q.obj K) ≅ K.obj.homology n :=
  (DerivedCategory.homologyFunctor D n).mapIso ((quotientCompQhIso D).app K.obj) ≪≫
    (DerivedCategory.homologyFunctorFactors D n).app K.obj

@[reassoc]
private theorem homologyOfPlusComplexIso_hom_naturality
    {K L : CochainComplex.Plus D} (f : K ⟶ L) (n : ℤ) :
    (H D n).map (Plus.Q.map f) ≫ (homologyOfPlusComplexIso L n).hom =
      (homologyOfPlusComplexIso K n).hom ≫ homologyMap f.hom n := by
  let α := Functor.isoWhiskerRight (quotientCompQhIso D) (DerivedCategory.homologyFunctor D n) ≪≫
    DerivedCategory.homologyFunctorFactors D n
  exact α.hom.naturality f.hom

/-- On a single module, the bounded below total right derived functor
is represented by applying the functor to an ordinary injective
resolution and extending by zero in the negative degrees. -/
def totalOnInjectives_singleIso_of_resolution {X : C} (I : InjectiveResolution X) :
    (totalOnInjectives F).obj ((S C 0).obj X) ≅
      Plus.Q.obj (⟨((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend e, 0,
        inferInstance⟩ : CochainComplex.Plus D) := by
  let K := extendInjectiveResolution I
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj K
  let aug := resolutionAugmentation I
  haveI : QuasiIso aug.hom := by
    change QuasiIso ((extendSingleIso e X 0 0 rfl).inv ≫ extendMap I.ι e)
    infer_instance
  haveI : IsIso (Plus.Q.map aug) := by
    letI : IsIso ((Plus.ι : Plus C ⥤ DerivedCategory C).map (Plus.Q.map aug)) := by
      change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map aug.hom))
      exact (NatIso.isIso_map_iff (quotientCompQhIso C) aug.hom).mpr
        ((DerivedCategory.isIso_Q_map_iff_quasiIso C aug.hom).mpr inferInstance)
    exact isIso_of_reflects_iso _ (Plus.ι : Plus C ⥤ DerivedCategory C)
  let ex := (singlePlusQuotientIso (C := C)).app X
  let eF := (injectivePlusComputesDerived F).app K
  let J' : CochainComplex.Plus D := ⟨((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend e,
    0, inferInstance⟩
  let eJ : F.mapCochainComplexPlus.obj J ≅ J' :=
    (CochainComplex.Plus.ι D).preimageIso (mapExtendCochainIso F I.cocomplex)
  exact (totalOnInjectivesIso F).app ((S C 0).obj X) ≪≫
    F.rightDerivedFunctorPlus.mapIso (ex ≪≫ asIso (Plus.Q.map aug)) ≪≫ eF ≪≫ Plus.Q.mapIso eJ

private abbrev applyExtendResolutionMap {X Y : C} {I : InjectiveResolution X}
    {J : InjectiveResolution Y} (f : I.cocomplex ⟶ J.cocomplex) :
    (⟨((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend e, 0,
        inferInstance⟩ : CochainComplex.Plus D) ⟶
      (⟨((F.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extend e, 0,
        inferInstance⟩ : CochainComplex.Plus D) :=
  ObjectProperty.homMk (extendMap ((F.mapHomologicalComplex (.up ℕ)).map f) e)

@[reassoc]
private theorem totalOnInjectives_singleIso_of_resolution_hom_naturality
    {X Y : C} (f : X ⟶ Y) (I : InjectiveResolution X) (J : InjectiveResolution Y) :
    (totalOnInjectives F).map ((S C 0).map f) ≫ (totalOnInjectives_singleIso_of_resolution F J).hom =
      (totalOnInjectives_singleIso_of_resolution F I).hom ≫
        Plus.Q.map (applyExtendResolutionMap F (InjectiveResolution.desc f J I)) := by
  let φ := InjectiveResolution.desc f J I
  let i := (InjectiveObject.ι C).mapCochainComplexPlus
  let f₁ := extendInjectiveResolutionMap φ
  let f₂ := applyExtendResolutionMap F φ
  let ψ (K : CochainComplex C ℕ) (hK : CochainComplex.IsStrictlyGE (K.extend e) 0) :=
    (CochainComplex.Plus.ι D).preimageIso (X := F.mapCochainComplexPlus.obj ⟨K.extend e, 0, hK⟩)
      (Y := ⟨((F.mapHomologicalComplex (.up ℕ)).obj K).extend e, 0, inferInstance⟩)
      (mapExtendCochainIso F K)
  have h₁ := (totalOnInjectivesIso F).hom.naturality ((S C 0).map f)
  have h₂ := (singlePlusQuotientIso (C := C)).hom.naturality f
  have h₃ := resolutionAugmentation_naturality f I J
  have h₄ := (injectivePlusComputesDerived F).hom.naturality f₁
  have h₅ :
      F.mapCochainComplexPlus.map (i.map f₁) ≫ (ψ J.cocomplex inferInstance).hom =
        (ψ I.cocomplex inferInstance).hom ≫ f₂ := by
    apply (CochainComplex.Plus.ι D).map_injective
    simp only [ψ, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
    change (F.mapHomologicalComplex (.up ℤ)).map (i.map f₁).hom ≫ (mapExtendCochainIso F J.cocomplex).hom =
      (mapExtendCochainIso F I.cocomplex).hom ≫ extendMap ((F.mapHomologicalComplex (.up ℕ)).map φ) e
    rw [map_extendInjectiveResolutionMap]
    exact mapExtendCochainIso_hom_naturality F φ
  simp only [totalOnInjectives_singleIso_of_resolution, Iso.app_hom, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁]
  have h₂' := congrArg F.rightDerivedFunctorPlus.map h₂
  simp only [Functor.comp_map, Functor.map_comp] at h₂'
  rw [reassoc_of% h₂']
  have h₃' := congrArg (fun g ↦ F.rightDerivedFunctorPlus.map (Plus.Q.map g)) h₃
  simp only [Functor.map_comp] at h₃'
  rw [reassoc_of% h₃']
  simp only [Functor.comp_map] at h₄
  rw [reassoc_of% h₄]
  have h₅' := congrArg Plus.Q.map h₅
  simp only [Functor.map_comp] at h₅'
  rw [h₅']

/-- The two definitions of right derived cohomology agree in every
nonnegative degree, through the same injective resolution. -/
def totalOnInjectives_singleHomologyIso (X : C) (n : ℕ) :
    (H D (n : ℤ)).obj ((totalOnInjectives F).obj ((S C 0).obj X)) ≅ (F.rightDerived n).obj X := by
  let I := InjectiveResolution.of X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let J : CochainComplex.Plus D := ⟨K.extend e, 0, inferInstance⟩
  exact (H D (n : ℤ)).mapIso (totalOnInjectives_singleIso_of_resolution F I) ≪≫
    homologyOfPlusComplexIso J (n : ℤ) ≪≫ K.extendHomologyIso e (j := n) rfl ≪≫
    (I.isoRightDerivedObj F n).symm

/-- The comparison between total cohomology of a single object and the
ordinary right derived functor is natural in the object. -/
def totalOnInjectives_singleHomologyNatIso (n : ℕ) :
    S C 0 ⋙ totalOnInjectives F ⋙ H D (n : ℤ) ≅ F.rightDerived n := by
  refine NatIso.ofComponents (fun X ↦ totalOnInjectives_singleHomologyIso F X n) ?_
  intro X Y f
  let I := InjectiveResolution.of X
  let J := InjectiveResolution.of Y
  let φ := InjectiveResolution.desc f J I
  let g := (F.mapHomologicalComplex (.up ℕ)).map φ
  let Hn := H D (n : ℤ)
  have h₁ := congrArg Hn.map (totalOnInjectives_singleIso_of_resolution_hom_naturality F f I J)
  simp only [Functor.map_comp] at h₁
  have h₂ := homologyOfPlusComplexIso_hom_naturality (applyExtendResolutionMap F φ) (n : ℤ)
  have h₃ :
      homologyMap (applyExtendResolutionMap F φ).hom (n : ℤ) ≫
        (((F.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extendHomologyIso e (j := n) rfl).hom =
      (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendHomologyIso e (j := n) rfl).hom ≫
        homologyMap g n :=
    extendHomologyIso_hom_naturality g e (j := n) (hj' := rfl)
  have h₄ := InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ
    (InjectiveResolution.desc_commutes_zero f J I) F n
  change (I.isoRightDerivedObj F n).inv ≫ (F.rightDerived n).map f =
    homologyMap g n ≫ (J.isoRightDerivedObj F n).inv at h₄
  simp only [totalOnInjectives_singleHomologyIso, Iso.app_hom, Functor.comp_map, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]
  simp only [I, J, ← h₄] <;> rfl

/-- The total right derived functor on a single object has no negative
cohomology. -/
theorem totalOnInjectives_singleHomology_isZero_of_neg (X : C) (n : ℤ) (hn : n < 0) :
    IsZero ((H D n).obj ((totalOnInjectives F).obj ((S C 0).obj X))) := by
  let I := InjectiveResolution.of X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let J : CochainComplex.Plus D := ⟨K.extend e, 0, inferInstance⟩
  have h : IsZero (J.obj.homology n) := by
    change IsZero ((K.extend e).homology n)
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact CochainComplex.exactAt_of_isGE (K.extend e) 0 n hn
  exact h.of_iso ((H D n).mapIso (totalOnInjectives_singleIso_of_resolution F I) ≪≫
    homologyOfPlusComplexIso J n)

section Composition

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E] [EnoughInjectives D]
  (G : D ⥤ E) [G.Additive] [F.PreservesInjectiveObjects]

/-- The upper corner of derived composition is natural on any family
of modules satisfying the two cohomological bounds. -/
def rightDerivedCompositionTopIso {J : Type*} [Category* J] (L : J ⥤ C) (q p : ℕ)
    (hF : ∀ (X : J) (n : ℕ), q < n → IsZero ((F.rightDerived n).obj (L.obj X)))
    (hG : ∀ (X : J) (a m : ℕ), a < q → p < m →
      IsZero ((G.rightDerived m).obj ((F.rightDerived a).obj (L.obj X)))) :
    L ⋙ (F ⋙ G).rightDerived (q + p) ≅ L ⋙ F.rightDerived q ⋙ G.rightDerived p := by
  let U := L ⋙ S C 0
  have hU (X : J) : ((U ⋙ totalOnInjectives F).obj X).IsLE (q : ℤ) := by
    rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    intro j hj
    have he : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
    have hi := (hF X j.toNat (by omega)).of_iso
      (totalOnInjectives_singleHomologyIso F (L.obj X) j.toNat)
    change IsZero ((H D j).obj ((U ⋙ totalOnInjectives F).obj X))
    rwa [he] at hi
  have hT (X : J) (a m : ℤ) (ha : a < q) (hm : p < m) :
      IsZero ((S D 0 ⋙ totalOnInjectives G ⋙ H E m).obj
        ((U ⋙ totalOnInjectives F ⋙ H D a).obj X)) := by
    by_cases hneg : a < 0
    · exact (S D 0 ⋙ totalOnInjectives G ⋙ H E m).map_isZero
        (totalOnInjectives_singleHomology_isZero_of_neg F (L.obj X) a hneg)
    · let i := a.toNat
      let j := m.toNat
      have hi : (i : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have hj : (j : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have e₁ : (U ⋙ totalOnInjectives F ⋙ H D a).obj X ≅ (F.rightDerived i).obj (L.obj X) := by
        rw [← hi]
        exact totalOnInjectives_singleHomologyIso F (L.obj X) i
      have e₂ : (S D 0 ⋙ totalOnInjectives G ⋙ H E m).obj ((F.rightDerived i).obj (L.obj X)) ≅
          (G.rightDerived j).obj ((F.rightDerived i).obj (L.obj X)) := by
        rw [← hj]
        exact totalOnInjectives_singleHomologyIso G ((F.rightDerived i).obj (L.obj X)) j
      exact (hG X i j (by omega) (by omega)).of_iso
        (((S D 0 ⋙ totalOnInjectives G ⋙ H E m).mapIso e₁) ≪≫ e₂)
  let α := compositionTopCohomologyIso_of_cohomologyBounds F G U (q : ℤ) (p : ℤ) hU hT
  have e₀ : U ⋙ totalOnInjectives (F ⋙ G) ⋙ H E ((q : ℤ) + p) ≅ L ⋙ (F ⋙ G).rightDerived (q + p) := by
    simpa only [Nat.cast_add] using
      ((Functor.associator L (S C 0) _) ≪≫
        Functor.isoWhiskerLeft L (totalOnInjectives_singleHomologyNatIso (F ⋙ G) (q + p)))
  let e₁ : U ⋙ totalOnInjectives F ⋙ H D (q : ℤ) ≅ L ⋙ F.rightDerived q :=
    Functor.associator L (S C 0) _ ≪≫ Functor.isoWhiskerLeft L (totalOnInjectives_singleHomologyNatIso F q)
  exact e₀.symm ≪≫ α ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫
    Functor.isoWhiskerLeft _ (totalOnInjectives_singleHomologyNatIso G p) ≪≫
    Functor.associator L (F.rightDerived q) (G.rightDerived p)

/-- The comparison at a single module requires bounds only for its own
inner cohomology and the outer cohomology of those objects. -/
def rightDerivedCompositionTopIsoObj (X : C) (q p : ℕ)
    (hF : ∀ n : ℕ, q < n → IsZero ((F.rightDerived n).obj X))
    (hG : ∀ a m : ℕ, a < q → p < m →
      IsZero ((G.rightDerived m).obj ((F.rightDerived a).obj X))) :
    ((F ⋙ G).rightDerived (q + p)).obj X ≅ (G.rightDerived p).obj ((F.rightDerived q).obj X) :=
  (rightDerivedCompositionTopIso F G ((Functor.const (Discrete PUnit.{1})).obj X) q p
    (fun _ ↦ hF) (fun _ ↦ hG)).app ⟨PUnit.unit⟩

end Composition

end ClassicalFPP.RightDerived
