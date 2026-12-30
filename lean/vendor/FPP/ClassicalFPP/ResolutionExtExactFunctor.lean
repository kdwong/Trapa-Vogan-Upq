import ClassicalFPP.ExactFunctorExtRepresentatives
import ClassicalFPP.ResolutionExtensionComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

section Shift

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
  (F : C ⥤ D) [F.CommShift ℤ] {A B A' B' : C} {n : ℤ}

private theorem map_shiftedHom_precomp (a : A' ⟶ A) (f : ShiftedHom A B n) :
    ShiftedHom.map (a ≫ f) F = F.map a ≫ f.map F := by
  rw [← ShiftedHom.mk₀_comp 0 rfl a, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp]

private theorem map_shiftedHom_postcomp (f : ShiftedHom A B n) (b : B ⟶ B') :
    ShiftedHom.map (f ≫ b⟦n⟧') F = f.map F ≫ (F.map b)⟦n⟧' := by
  rw [← ShiftedHom.comp_mk₀ f 0 rfl, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]

end Shift

section Components

open HomologicalComplex

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive] {U V W : CochainComplex C ℤ} {p q k : ℤ}

private theorem cocycleHom_component (z : Cocycle U V k) (h : p + k = q) :
    (Cocycle.equivHomShift.symm z).f p ≫ (V.shiftFunctorObjXIso k p q h.symm).hom =
      (z : Cochain U V k).v p q h := by
  rw [Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ _ _ _ _ _ _ _ h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem shifted_component_naturality (a : V ⟶ W) (h : p + k = q) :
    ((shiftFunctor (CochainComplex C ℤ) k).map a).f p ≫
        (W.shiftFunctorObjXIso k p q h.symm).hom =
      (V.shiftFunctorObjXIso k p q h.symm).hom ≫ a.f q := by
  subst q
  change a.f (p + k) ≫ 𝟙 _ = 𝟙 _ ≫ a.f (p + k)
  rw [Category.comp_id, Category.id_comp]

local notation "K" => F.mapHomologicalComplex (ComplexShape.up ℤ)

private theorem map_shiftedHom_component (f : ShiftedHom U V k) (h : p + k = q) :
    (f.map (K)).f p ≫ (CochainComplex.shiftFunctorObjXIso ((K).obj V) k p q h.symm).hom =
      F.map (f.f p ≫ (V.shiftFunctorObjXIso k p q h.symm).hom) := by
  subst q
  rw [ShiftedHom.map, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  change (F.map (f.f p) ≫ 𝟙 _) ≫ 𝟙 _ = F.map (f.f p ≫ 𝟙 _)
  simp only [Category.comp_id]

end Components

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasExt C] [HasExt D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] {X Y : C} {n : ℕ}

local notation "S" => CochainComplex.singleFunctor _ 0
local notation "Q" => DerivedCategory.Q
local notation "K" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "s" => F.mapCochainComplexSingleFunctor 0

section Injective

variable [F.PreservesInjectiveObjects] (I : InjectiveResolution Y)
local notation "I₀" => RightDerived.mapInjectiveResolution F I
local notation "eI" => mapExtendIso F ComplexShape.embeddingUpNat I.cocomplex

set_option backward.isDefEq.respectTransparency false in
/-- The action of an exact functor on an injective Ext class is computed by
the transported cocycle in the mapped injective resolution. -/
theorem ext_mapExactFunctor_injectiveClass
    (z : Cocycle ((S).obj X) I.cochainComplex n)
    (z₀ : Cocycle ((S).obj (F.obj X)) (I₀).cochainComplex n)
    (hz : (s).inv.app X ≫ ShiftedHom.map (Cocycle.equivHomShift.symm z) (K) ≫
        ((eI).hom)⟦(n : ℤ)⟧' = Cocycle.equivHomShift.symm z₀) :
    (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor F =
      (I₀).extEquivCohomologyClass.symm (.mk z₀) := by
  let f : ShiftedHom ((S).obj X) I.cochainComplex (n : ℤ) := Cocycle.equivHomShift.symm z
  let g : ShiftedHom ((S).obj (F.obj X)) (I₀).cochainComplex (n : ℤ) := Cocycle.equivHomShift.symm z₀
  let E : Ext X Y n := I.extEquivCohomologyClass.symm (.mk z)
  let E₀ : Ext (F.obj X) (F.obj Y) n := (I₀).extEquivCohomologyClass.symm (.mk z₀)
  have hm := ext_mapExactFunctor_rightRepresentative F I.ι' f E (injectiveExt_rightRepresentative I z)
  have ha : (Q).map (I₀).ι' = (Q).map ((s).inv.app Y ≫ (K).map I.ι') ≫ (Q).map (eI).hom := by
    rw [← mapInjectiveResolution_extension_coaugmentation F I, Functor.map_comp]
    rfl
  have hc : (Q).map ((s).inv.app X) ≫ (f.map (K)).map Q ≫
        ((Q).map (eI).hom)⟦(n : ℤ)⟧' = g.map Q := by
    have h := congrArg
      (fun w : ShiftedHom ((S).obj (F.obj X)) (I₀).cochainComplex (n : ℤ) ↦ w.map Q) hz
    change ShiftedHom.map ((s).inv.app X ≫ f.map (K) ≫ ((eI).hom)⟦(n : ℤ)⟧') Q = g.map Q at h
    rw [map_shiftedHom_precomp, map_shiftedHom_postcomp] at h
    exact h
  apply Ext.ext
  change (E.mapExactFunctor F).hom = E₀.hom
  apply (cancel_mono (((Q).map (I₀).ι')⟦(n : ℤ)⟧')).mp
  calc
    _ = (E.mapExactFunctor F).hom ≫
        ((Q).map ((s).inv.app Y ≫ (K).map I.ι') ≫ (Q).map (eI).hom)⟦(n : ℤ)⟧' :=
      congrArg (fun v ↦ (E.mapExactFunctor F).hom ≫ v⟦(n : ℤ)⟧') ha
    _ = g.map Q := by
      rw [Functor.map_comp, ← Category.assoc, hm, Category.assoc]
      exact hc
    _ = _ := (injectiveExt_rightRepresentative I₀ z₀).symm

set_option backward.isDefEq.respectTransparency false in
/-- Applying an exact functor to the Ext class of an injective cocycle amounts
to applying the functor to the representing morphism. -/
theorem ext_mapExactFunctor_injectiveMk {m : ℕ} (hm : n + 1 = m)
    (a : X ⟶ I.cocomplex.X n) (ha : a ≫ I.cocomplex.d n m = 0) :
    (I.extMk a m hm ha).mapExactFunctor F =
      (I₀).extMk (F.map a) m hm (by
        change F.map a ≫ F.map (I.cocomplex.d n m) = 0
        rw [← F.map_comp, ha, F.map_zero]) := by
  let h : 0 + (n : ℤ) = (n : ℤ) := zero_add _
  let z : Cocycle ((S).obj X) I.cochainComplex n :=
    Cocycle.fromSingleMk (a ≫ (I.cochainComplexXIso n n rfl).inv) h m (by omega)
      (by simp [I.cochainComplex_d _ _ n m rfl rfl, reassoc_of% ha])
  have ha₀ : F.map a ≫ (I₀).cocomplex.d n m = 0 := by
    change F.map a ≫ F.map (I.cocomplex.d n m) = 0
    rw [← F.map_comp, ha, F.map_zero]
  let z₀ : Cocycle ((S).obj (F.obj X)) (I₀).cochainComplex n :=
    Cocycle.fromSingleMk (F.map a ≫ ((I₀).cochainComplexXIso n n rfl).inv) h m (by omega)
      (by simp [InjectiveResolution.cochainComplex_d _ _ _ n m rfl rfl, reassoc_of% ha₀])
  change (I.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor F =
    (I₀).extEquivCohomologyClass.symm (.mk z₀)
  apply ext_mapExactFunctor_injectiveClass F I z z₀
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_mono (((I₀).cochainComplex.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) h.symm).hom)).mp
  simp only [HomologicalComplex.comp_f, Category.assoc]
  let e : (K).obj I.cochainComplex ≅ (I₀).cochainComplex := eI
  let u : (S).obj (F.obj X) ⟶ (K).obj ((S).obj X) := (s).inv.app X
  change u.f 0 ≫ (ShiftedHom.map (Cocycle.equivHomShift.symm z) (K)).f 0 ≫
      ((shiftFunctor (CochainComplex D ℤ) (n : ℤ)).map e.hom).f 0 ≫
      ((I₀).cochainComplex.shiftFunctorObjXIso (n : ℤ) 0 (n : ℤ) h.symm).hom = _
  rw [shifted_component_naturality e.hom h,
    ← Category.assoc ((ShiftedHom.map (Cocycle.equivHomShift.symm z) (K)).f 0),
    map_shiftedHom_component F (Cocycle.equivHomShift.symm z) h,
    cocycleHom_component z h, cocycleHom_component z₀ h]
  change ((s).inv.app X).f 0 ≫ F.map ((Cochain.fromSingleMk _ h).v 0 n h) ≫
    (eI).hom.f n = (Cochain.fromSingleMk _ h).v 0 n h
  rw [Cochain.fromSingleMk_v, Cochain.fromSingleMk_v, Functor.mapCochainComplexSingleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    mapExtendIso_hom_f F ComplexShape.embeddingUpNat I.cocomplex (i := n) (by rfl)]
  simp only [F.map_comp, Category.assoc]
  let d := F.mapIso (I.cochainComplexXIso n n rfl)
  let d₀ := (I₀).cochainComplexXIso n n rfl
  let b := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj X)
  let c := F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X)
  change b.hom ≫ c.inv ≫ c.hom ≫ F.map a ≫ d.inv ≫ d.hom ≫ d₀.inv =
    b.hom ≫ F.map a ≫ d₀.inv
  simp only [Iso.inv_hom_id_assoc]

end Injective

section Projective

variable [F.PreservesProjectiveObjects] (P : ProjectiveResolution X)
local notation "P₀" => F.mapProjectiveResolution P
local notation "eP" => mapExtendIso F ComplexShape.embeddingDownNat P.complex

set_option backward.isDefEq.respectTransparency false in
/-- The action of an exact functor on a projective Ext class is computed by
the transported cocycle in the mapped projective resolution. -/
theorem ext_mapExactFunctor_projectiveClass
    (z : Cocycle P.cochainComplex ((S).obj Y) n)
    (z₀ : Cocycle (P₀).cochainComplex ((S).obj (F.obj Y)) n)
    (hz : (eP).hom ≫ Cocycle.equivHomShift.symm z₀ =
      ShiftedHom.map (Cocycle.equivHomShift.symm z) (K) ≫ ((s).hom.app Y)⟦(n : ℤ)⟧') :
    (P.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor F =
      (P₀).extEquivCohomologyClass.symm (.mk z₀) := by
  let f : ShiftedHom P.cochainComplex ((S).obj Y) (n : ℤ) := Cocycle.equivHomShift.symm z
  let g : ShiftedHom (P₀).cochainComplex ((S).obj (F.obj Y)) (n : ℤ) := Cocycle.equivHomShift.symm z₀
  let E : Ext X Y n := P.extEquivCohomologyClass.symm (.mk z)
  let E₀ : Ext (F.obj X) (F.obj Y) n := (P₀).extEquivCohomologyClass.symm (.mk z₀)
  have hm := ext_mapExactFunctor_leftRepresentative F P.π' f E (projectiveExt_leftRepresentative P z)
  have ha : (Q).map ((K).map P.π' ≫ (s).hom.app X) = (Q).map (eP).hom ≫ (Q).map (P₀).π' :=
    (congrArg (Q).map (mapProjectiveResolution_extension_augmentation F P)).symm.trans
      ((Q).map_comp (eP).hom (P₀).π')
  have hc : (Q).map (eP).hom ≫ g.map Q =
      (f.map (K)).map Q ≫ ((Q).map ((s).hom.app Y))⟦(n : ℤ)⟧' := by
    have h := congrArg
      (fun w : ShiftedHom ((K).obj P.cochainComplex) ((S).obj (F.obj Y)) (n : ℤ) ↦ w.map Q) hz
    change ShiftedHom.map ((eP).hom ≫ g) Q =
      ShiftedHom.map (f.map (K) ≫ ((s).hom.app Y)⟦(n : ℤ)⟧') Q at h
    rw [map_shiftedHom_precomp, map_shiftedHom_postcomp] at h
    exact h
  apply Ext.ext
  change (E.mapExactFunctor F).hom = E₀.hom
  apply (cancel_epi ((Q).map (eP).hom ≫ (Q).map (P₀).π')).mp
  calc
    _ = (Q).map ((K).map P.π' ≫ (s).hom.app X) ≫ (E.mapExactFunctor F).hom :=
      congrArg (· ≫ (E.mapExactFunctor F).hom) ha.symm
    _ = (Q).map (eP).hom ≫ g.map Q := hm.trans hc.symm
    _ = _ := (congrArg ((Q).map (eP).hom ≫ ·) (projectiveExt_leftRepresentative P₀ z₀).symm).trans
      (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Applying an exact functor to the Ext class of a projective cocycle amounts
to applying the functor to the representing morphism. -/
theorem ext_mapExactFunctor_projectiveMk {m : ℕ} (hm : n + 1 = m)
    (a : P.complex.X n ⟶ Y) (ha : P.complex.d m n ≫ a = 0) :
    (P.extMk a m hm ha).mapExactFunctor F =
      (P₀).extMk (F.map a) m hm (by
        change F.map (P.complex.d m n) ≫ F.map a = 0
        rw [← F.map_comp, ha, F.map_zero]) := by
  let h : -(n : ℤ) + (n : ℤ) = 0 := neg_add_cancel _
  let z : Cocycle P.cochainComplex ((S).obj Y) n :=
    Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ a) h (-m) (by omega)
      (by simpa [P.cochainComplex_d _ _ m n rfl rfl] using ha)
  have ha₀ : (P₀).complex.d m n ≫ F.map a = 0 := by
    change F.map (P.complex.d m n) ≫ F.map a = 0
    rw [← F.map_comp, ha, F.map_zero]
  let z₀ : Cocycle (P₀).cochainComplex ((S).obj (F.obj Y)) n :=
    Cocycle.toSingleMk (((P₀).cochainComplexXIso (-n) n rfl).hom ≫ F.map a) h (-m) (by omega)
      (by simpa [ProjectiveResolution.cochainComplex_d _ _ _ m n rfl rfl] using ha₀)
  change (P.extEquivCohomologyClass.symm (.mk z)).mapExactFunctor F =
    (P₀).extEquivCohomologyClass.symm (.mk z₀)
  apply ext_mapExactFunctor_projectiveClass F P z z₀
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i + (n : ℤ) = 0
  · have hi' : i = -(n : ℤ) := by omega
    subst i
    apply (cancel_mono ((((S).obj (F.obj Y)).shiftFunctorObjXIso (n : ℤ) (-n) 0 h.symm).hom)).mp
    simp only [HomologicalComplex.comp_f, Category.assoc]
    let e : (K).obj P.cochainComplex ≅ (P₀).cochainComplex := eP
    let u : (K).obj ((S).obj Y) ⟶ (S).obj (F.obj Y) := (s).hom.app Y
    change e.hom.f (-n) ≫ (Cocycle.equivHomShift.symm z₀).f (-n) ≫
        (((S).obj (F.obj Y)).shiftFunctorObjXIso (n : ℤ) (-n) 0 h.symm).hom =
      (ShiftedHom.map (Cocycle.equivHomShift.symm z) (K)).f (-n) ≫
        ((shiftFunctor (CochainComplex D ℤ) (n : ℤ)).map u).f (-n) ≫
        (((S).obj (F.obj Y)).shiftFunctorObjXIso (n : ℤ) (-n) 0 h.symm).hom
    rw [cocycleHom_component z₀ h, shifted_component_naturality u h,
      ← Category.assoc ((ShiftedHom.map (Cocycle.equivHomShift.symm z) (K)).f (-n)),
      map_shiftedHom_component F (Cocycle.equivHomShift.symm z) h, cocycleHom_component z h]
    change (eP).hom.f (-n) ≫ (Cochain.toSingleMk _ h).v (-n) 0 h =
      F.map ((Cochain.toSingleMk _ h).v (-n) 0 h) ≫ ((s).hom.app Y).f 0
    rw [Cochain.toSingleMk_v, Cochain.toSingleMk_v, Functor.mapCochainComplexSingleFunctor,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      mapExtendIso_hom_f F ComplexShape.embeddingDownNat P.complex (i := n) (by rfl)]
    simp only [F.map_comp, Category.assoc]
    let d := F.mapIso (P.cochainComplexXIso (-n) n rfl)
    let d₀ := (P₀).cochainComplexXIso (-n) n rfl
    let b := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj Y)
    let c := F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y)
    change d.hom ≫ d₀.inv ≫ d₀.hom ≫ F.map a ≫ b.inv =
      d.hom ≫ F.map a ≫ c.inv ≫ c.hom ≫ b.inv
    simp only [Iso.inv_hom_id_assoc]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (F.obj Y) _ hi).eq_of_tgt _ _

end Projective

end ClassicalFPP
