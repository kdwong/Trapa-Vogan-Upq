import ClassicalFPP.MapComplexExtension
import ClassicalFPP.LeftDerivedProjection
import ClassicalFPP.RightDerivedProjection
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Projective.Extend

noncomputable section

open CategoryTheory HomologicalComplex

namespace ClassicalFPP

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {X : C}

local notation "K" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "s" => HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0

section Injective

variable [F.PreservesInjectiveObjects] (I : InjectiveResolution X)

local notation "I₀" => RightDerived.mapInjectiveResolution F I
local notation "eI" => mapExtendIso F ComplexShape.embeddingUpNat I.cocomplex

/-- The degree-zero coaugmentation of the mapped injective resolution is the
image of the original degree-zero coaugmentation. -/
theorem mapInjectiveResolution_coaugmentation_zero : (I₀).ι.f 0 = F.map (I.ι.f 0) := by
  change ((HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app X).f 0 ≫
    F.map (I.ι.f 0) = _
  rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change (𝟙 (F.obj X) ≫ F.map (𝟙 X)) ≫ F.map (I.ι.f 0) = _
  rw [F.map_id, Category.id_comp, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coaugmentation of the extended mapped injective resolution is
obtained by applying the functor to the extended coaugmentation. -/
theorem mapInjectiveResolution_extension_coaugmentation :
    ((s).inv.app X ≫ (K).map I.ι') ≫ (eI).hom = (I₀).ι' := by
  apply HomologicalComplex.from_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    mapExtendIso_hom_f F ComplexShape.embeddingUpNat I.cocomplex (i := 0) (by rfl),
    (I₀).ι'_f_zero, mapInjectiveResolution_coaugmentation_zero]
  change (_ ≫ F.map (I.ι'.f 0)) ≫ _ =
    (singleObjXSelf (.up ℤ) 0 (F.obj X)).hom ≫ F.map (I.ι.f 0) ≫ _
  rw [I.ι'_f_zero]
  simp only [F.map_comp, Category.assoc]
  let a := F.mapIso (singleObjXSelf (.up ℤ) 0 X)
  let b := singleObjXSelf (.up ℤ) 0 (F.obj X)
  let d := F.mapIso (I.cochainComplexXIso 0 0 rfl)
  let d₀ := (I₀).cochainComplexXIso 0 0 rfl
  let ι : X ⟶ I.cocomplex.X 0 := I.ι.f 0
  change b.hom ≫ a.inv ≫ a.hom ≫ F.map ι ≫ d.inv ≫ d.hom ≫ d₀.inv =
    b.hom ≫ F.map ι ≫ d₀.inv
  simp only [Iso.inv_hom_id_assoc]

end Injective

section Projective

variable [F.PreservesProjectiveObjects] (P : ProjectiveResolution X)

local notation "P₀" => F.mapProjectiveResolution P
local notation "eP" => mapExtendIso F ComplexShape.embeddingDownNat P.complex

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of the extended mapped projective resolution is
obtained by applying the functor to the extended augmentation. -/
theorem mapProjectiveResolution_extension_augmentation :
    (eP).hom ≫ (P₀).π' = (K).map P.π' ≫ (s).hom.app X := by
  apply HomologicalComplex.to_single_hom_ext
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    mapExtendIso_hom_f F ComplexShape.embeddingDownNat P.complex (i := 0) (by rfl),
    (P₀).π'_f_zero, LeftDerived.mapProjectiveResolution_augmentation_zero]
  change _ = F.map (P.π'.f 0) ≫ _
  rw [P.π'_f_zero]
  simp only [F.map_comp, Category.assoc]
  let a := F.mapIso (singleObjXSelf (.up ℤ) 0 X)
  let b := singleObjXSelf (.up ℤ) 0 (F.obj X)
  let d := F.mapIso (P.cochainComplexXIso 0 0 rfl)
  let d₀ := (P₀).cochainComplexXIso 0 0 rfl
  let π : P.complex.X 0 ⟶ X := P.π.f 0
  change d.hom ≫ d₀.inv ≫ d₀.hom ≫ F.map π ≫ b.inv =
    d.hom ≫ F.map π ≫ a.inv ≫ a.hom ≫ b.inv
  simp only [Iso.inv_hom_id_assoc]

end Projective

end ClassicalFPP
