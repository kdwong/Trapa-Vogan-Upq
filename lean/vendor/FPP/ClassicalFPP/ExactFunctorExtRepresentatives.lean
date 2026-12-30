import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Projective.Ext

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ClassicalFPP

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "S" => CochainComplex.singleFunctor _ 0
local notation "Q" => DerivedCategory.Q
local notation "K" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "A" => F.mapDerivedCategory
local notation "b" => F.mapDerivedCategoryFactors
local notation "s" => F.mapCochainComplexSingleFunctor 0
local notation "t" => F.mapDerivedCategorySingleFunctor 0

set_option backward.isDefEq.respectTransparency false in
/-- The comparison between the exact functor on complexes and its derived functor
intertwines their maps on shifted morphisms. -/
theorem exactFunctor_shiftedHom_comparison {L M : CochainComplex C ℤ} {d : ℤ}
    (f : ShiftedHom L M d) :
    (f.map Q).map (A) ≫ ((b).hom.app M)⟦d⟧' =
      (b).hom.app L ≫ (f.map (K)).map Q := by
  simpa only [ShiftedHom.comp_map, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] using
    ShiftedHom.map_naturality f (b).hom

variable [HasExt C] [HasExt D]

set_option backward.isDefEq.respectTransparency false in
/-- An exact functor carries an Ext representative with a quasi-isomorphism
out of the coefficient object to the corresponding representative of its image. -/
theorem ext_mapExactFunctor_rightRepresentative {X Y : C} {n : ℕ}
    {L : CochainComplex C ℤ} (i : (S).obj Y ⟶ L)
    (f : ShiftedHom ((S).obj X) L (n : ℤ)) (e : Ext X Y n)
    (h : e.hom ≫ ((Q).map i)⟦(n : ℤ)⟧' = f.map Q) :
    (e.mapExactFunctor F).hom ≫ ((Q).map ((s).inv.app Y ≫ (K).map i))⟦(n : ℤ)⟧' =
      ((Q).map ((s).inv.app X)) ≫ (f.map (K)).map Q := by
  have hi : (t).hom.app Y ≫ (Q).map ((s).inv.app Y ≫ (K).map i) =
      (A).map ((Q).map i) ≫ (b).hom.app L := by
    rw [Functor.map_comp, ← F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app,
      Category.assoc, Iso.hom_inv_id_app_assoc, F.mapDerivedCategoryFactors_hom_naturality]
    rfl
  have hx : (t).inv.app X ≫ (b).hom.app ((S).obj X) = (Q).map ((s).inv.app X) :=
    F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app X
  have hm : e.hom.map (A) ≫ ((A).map ((Q).map i))⟦(n : ℤ)⟧' = (f.map Q).map (A) := by
    rw [← ShiftedHom.comp_mk₀ _ 0 rfl, ← ShiftedHom.map_mk₀, ← ShiftedHom.map_comp,
      ShiftedHom.comp_mk₀, h]
  rw [Ext.mapExactFunctor_hom, Category.assoc, Category.assoc]
  rw [← (shiftFunctor _ (n : ℤ)).map_comp, hi, Functor.map_comp,
    ← Category.assoc (e.hom.map (A)), hm,
    exactFunctor_shiftedHom_comparison, reassoc_of% hx]

set_option backward.isDefEq.respectTransparency false in
/-- An exact functor carries an Ext representative with a quasi-isomorphism
into the source object to the corresponding representative of its image. -/
theorem ext_mapExactFunctor_leftRepresentative {X Y : C} {n : ℕ}
    {L : CochainComplex C ℤ} (i : L ⟶ (S).obj X)
    (f : ShiftedHom L ((S).obj Y) (n : ℤ)) (e : Ext X Y n)
    (h : (Q).map i ≫ e.hom = f.map Q) :
    (Q).map ((K).map i ≫ (s).hom.app X) ≫ (e.mapExactFunctor F).hom =
      (f.map (K)).map Q ≫ ((Q).map ((s).hom.app Y))⟦(n : ℤ)⟧' := by
  have hi : (Q).map ((K).map i ≫ (s).hom.app X) ≫ (t).inv.app X =
      (b).inv.app L ≫ (A).map ((Q).map i) := by
    rw [Functor.map_comp, ← F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
    exact (b).inv.naturality i
  have hy : (b).inv.app ((S).obj Y) ≫ (t).hom.app Y = (Q).map ((s).hom.app Y) :=
    F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app Y
  have hm : (A).map ((Q).map i) ≫ e.hom.map (A) = (f.map Q).map (A) := by
    rw [← ShiftedHom.mk₀_comp 0 rfl, ← ShiftedHom.map_mk₀, ← ShiftedHom.map_comp,
      ShiftedHom.mk₀_comp, h]
  have hc : (b).inv.app L ≫ (f.map Q).map (A) =
      (f.map (K)).map Q ≫ ((b).inv.app ((S).obj Y))⟦(n : ℤ)⟧' := by
    rw [← cancel_mono (((b).hom.app ((S).obj Y))⟦(n : ℤ)⟧'), Category.assoc,
      Category.assoc, exactFunctor_shiftedHom_comparison F f, Iso.inv_hom_id_app_assoc,
      ← (shiftFunctor _ (n : ℤ)).map_comp, Iso.inv_hom_id_app]
    erw [(shiftFunctor (DerivedCategory D) (n : ℤ)).map_id, Category.comp_id]
  rw [Ext.mapExactFunctor_hom]
  rw [reassoc_of% hi, ← Category.assoc ((A).map ((Q).map i)), hm, ← Category.assoc, hc,
    Category.assoc, ← (shiftFunctor _ (n : ℤ)).map_comp, hy]

section Resolution

open CochainComplex HomComplex

variable {X Y : C} {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The class of an injective cocycle is represented by that cocycle and the
coaugmentation of the injective resolution. -/
theorem injectiveExt_rightRepresentative (I : InjectiveResolution Y)
    (f : Cocycle ((S).obj X) I.cochainComplex n) :
    (I.extEquivCohomologyClass.symm (.mk f)).hom ≫ ((Q).map I.ι')⟦(n : ℤ)⟧' =
      ShiftedHom.map (Cocycle.equivHomShift.symm f) Q := by
  rw [I.extEquivCohomologyClass_symm_mk_hom]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, DerivedCategory.singleFunctorIsoCompQ,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp,
    Category.assoc, ← Functor.map_comp]
  change ShiftedHom.map (Cocycle.equivHomShift.symm f) Q ≫
      (CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).map
        (inv ((Q).map I.ι') ≫ 𝟙 ((Q).obj ((S).obj Y)) ≫ (Q).map I.ι') = _
  rw [Category.id_comp, IsIso.inv_hom_id,
    (CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The class of a projective cocycle is represented by that cocycle and the
augmentation of the projective resolution. -/
theorem projectiveExt_leftRepresentative (P : ProjectiveResolution X)
    (f : Cocycle P.cochainComplex ((S).obj Y) n) :
    (Q).map P.π' ≫ (P.extEquivCohomologyClass.symm (.mk f)).hom =
      ShiftedHom.map (Cocycle.equivHomShift.symm f) Q := by
  rw [P.extEquivCohomologyClass_symm_mk_hom]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, DerivedCategory.singleFunctorIsoCompQ,
    Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp, IsIso.hom_inv_id_assoc]
  change ShiftedHom.map (Cocycle.equivHomShift.symm f) Q ≫
      (CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).map
        (𝟙 ((Q).obj ((S).obj Y))) = _
  rw [(CategoryTheory.shiftFunctor (DerivedCategory C) (n : ℤ)).map_id, Category.comp_id]

end Resolution

end ClassicalFPP
