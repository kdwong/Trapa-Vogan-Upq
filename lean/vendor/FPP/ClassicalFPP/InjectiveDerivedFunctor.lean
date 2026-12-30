import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import ClassicalFPP.TopDerivedDegree

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

namespace ClassicalFPP.RightDerived

variable (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The bounded below derived category is computed by bounded below
complexes of injectives up to homotopy. -/
abbrev injectiveComparison :
    HomotopyCategory.Plus (InjectiveObject C) ⥤ DerivedCategory.Plus C :=
  (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

private theorem isKInjective_image (K : HomotopyCategory.Plus (InjectiveObject C)) :
    CochainComplex.IsKInjective
      ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K).obj.as := by
  let L := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K
  have hL : CochainComplex.plus C L.obj.as := by
    obtain ⟨K', hK'⟩ := L
    obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective K'
    exact (HomotopyCategory.plus_quotient_obj_iff M).mp hK'
  obtain ⟨n, hn⟩ := hL
  letI : CochainComplex.IsStrictlyGE L.obj.as n := hn
  letI (m : ℤ) : Injective (L.obj.as.X m) :=
    inferInstanceAs (Injective
      (((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K).obj.as.X m))
  exact CochainComplex.isKInjective_of_injective L.obj.as n

private theorem injectiveComparison_bijective
    (X Y : HomotopyCategory.Plus (InjectiveObject C)) :
    Function.Bijective ((injectiveComparison C).map : (X ⟶ Y) → _) := by
  let i := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  exact (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective (i.obj X) (i.obj Y)
    (isKInjective_image C Y)).comp ((Functor.FullyFaithful.ofFullyFaithful i).map_bijective X Y)

instance : (injectiveComparison C).Full where
  map_surjective := (injectiveComparison_bijective C _ _).surjective

instance : (injectiveComparison C).Faithful where
  map_injective h := (injectiveComparison_bijective C _ _).injective h

variable [EnoughInjectives C]

instance : (injectiveComparison C).IsEquivalence where

abbrev injectiveEquivalence : HomotopyCategory.Plus (InjectiveObject C) ≌ DerivedCategory.Plus C :=
  (injectiveComparison C).asEquivalence

instance : (injectiveEquivalence C).functor.CommShift ℤ :=
  inferInstanceAs ((injectiveComparison C).CommShift ℤ)

instance : (injectiveEquivalence C).inverse.CommShift ℤ :=
  (injectiveEquivalence C).commShiftInverse ℤ

instance : (injectiveEquivalence C).CommShift ℤ :=
  (injectiveEquivalence C).commShift_of_functor ℤ

instance : (injectiveEquivalence C).IsTriangulated :=
  Equivalence.IsTriangulated.mk' (injectiveEquivalence C)
    (by change (injectiveComparison C).IsTriangulated; infer_instance)

variable {C} {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
  [HasDerivedCategory D] [HasDerivedCategory E]

/-- The additive functor applied to bounded below injective representatives.
This presentation makes its compatibility with shifts and triangles explicit. -/
def totalOnInjectives (F : C ⥤ D) [F.Additive] :
    DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  (injectiveEquivalence C).inverse ⋙ (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙
    F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

instance (F : C ⥤ D) [F.Additive] : (totalOnInjectives F).CommShift ℤ := by
  unfold totalOnInjectives
  infer_instance

instance (F : C ⥤ D) [F.Additive] : (totalOnInjectives F).IsTriangulated := by
  unfold totalOnInjectives
  infer_instance

instance (F : C ⥤ D) [F.Additive] : (totalOnInjectives F).Additive := by
  unfold totalOnInjectives
  infer_instance

/-- The triangulated presentation agrees with the right derived functor
defined by localization. -/
def totalOnInjectivesIso (F : C ⥤ D) [F.Additive] :
    totalOnInjectives F ≅ F.rightDerivedFunctorPlus := by
  let i := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  let e := injectiveEquivalence C
  let η := F.rightDerivedFunctorPlusUnit
  letI (X : HomotopyCategory.Plus (InjectiveObject C)) : IsIso ((whiskerLeft i η).app X) := by
    change IsIso (η.app (i.obj X))
    infer_instance
  letI : IsIso (whiskerLeft i η) := NatIso.isIso_of_isIso_app _
  let u : i ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      e.functor ⋙ F.rightDerivedFunctorPlus :=
    asIso (whiskerLeft i η) ≪≫
      (Functor.associator i (DerivedCategory.Plus.Qh (C := C)) F.rightDerivedFunctorPlus).symm
  exact Functor.isoWhiskerLeft e.inverse u ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _

section Composition

variable [EnoughInjectives D] (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]

private def compositeDerivedUnit :
    (F ⋙ G).mapHomotopyCategoryPlus ⋙ Plus.Qh ⟶
      Plus.Qh ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
  whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv _ ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

/-- Composition of total right derived functors when the first functor
carries injectives to injectives. -/
def totalRightDerivedCompIso :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  let i := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  let L := (F ⋙ G).mapHomotopyCategoryPlus ⋙ Plus.Qh
  let η := compositeDerivedUnit F G
  have hη (K : HomotopyCategory.Plus (InjectiveObject C)) : IsIso (η.app (i.obj K)) := by
    letI (n : ℤ) :
        Injective ((F.mapHomotopyCategoryPlus.obj (i.obj K)).obj.as.X n) :=
      Functor.PreservesInjectiveObjects.injective_obj (F := F)
        (inferInstance : Injective ((i.obj K).obj.as.X n))
    haveI : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj (i.obj K))) :=
      inferInstance
    haveI : IsIso (F.rightDerivedFunctorPlusUnit.app (i.obj K)) := inferInstance
    dsimp only [η, compositeDerivedUnit, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
    infer_instance
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor η
      (HomotopyCategory.Plus.quasiIso C) :=
    ((HomotopyCategory.Plus.localizerMorphism_derives L).isRightDerivedFunctor_iff_isIso η).mpr hη
  exact Functor.rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnit η
    (HomotopyCategory.Plus.quasiIso C)

/-- The composite comparison in the triangulated presentation. -/
def totalOnInjectivesCompIso :
    totalOnInjectives (F ⋙ G) ≅ totalOnInjectives F ⋙ totalOnInjectives G :=
  totalOnInjectivesIso _ ≪≫ totalRightDerivedCompIso F G ≪≫
    Functor.isoWhiskerRight (totalOnInjectivesIso F).symm _ ≪≫
    Functor.isoWhiskerLeft _ (totalOnInjectivesIso G).symm

end Composition


variable [EnoughInjectives D] (F : C ⥤ D) (G : D ⥤ E)
  [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]

local notation "H" => DerivedCategory.Plus.homologyFunctor
local notation "S" => DerivedCategory.Plus.singleFunctor

def shiftedSingleCohomology (R : Plus D ⥤ Plus E) [R.CommShift ℤ]
    (a n : ℤ) :
    S D a ⋙ R ⋙ H E n ≅ S D 0 ⋙ R ⋙ H E (n - a) := by
  let P := shiftFunctor (Plus D) (-a)
  let Q := shiftFunctor (Plus E) (-a)
  let es : S D 0 ⋙ P ≅ S D a := (Plus.singleFunctors D).shiftIso (-a) a 0 (by lia)
  let eh : Q ⋙ H E n ≅ H E (n - a) :=
    (H E 0).shiftIso (-a) n (n - a) (by lia)
  exact Functor.isoWhiskerRight es.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator P R (H E n)).symm ≪≫
      Functor.isoWhiskerRight (R.commShiftIso (-a)) _ ≪≫
      Functor.associator R Q (H E n) ≪≫ Functor.isoWhiskerLeft _ eh)

/-- In the top degree of a derived composition, the outer bounds are
needed only on the cohomology objects of the chosen inner complexes. -/
def compositionTopCohomologyIso_of_cohomologyBounds
    {J : Type*} [Category* J] (L : J ⥤ Plus C) (q p : ℤ)
    (hF : ∀ X : J, ((L ⋙ totalOnInjectives F).obj X).IsLE q)
    (hG : ∀ (X : J) (a m : ℤ), a < q → p < m →
      IsZero ((S D 0 ⋙ totalOnInjectives G ⋙ H E m).obj
        ((L ⋙ totalOnInjectives F ⋙ H D a).obj X))) :
    L ⋙ totalOnInjectives (F ⋙ G) ⋙ H E (q + p) ≅
      (L ⋙ totalOnInjectives F ⋙ H D q) ⋙ (S D 0 ⋙ totalOnInjectives G ⋙ H E p) := by
  let U := L ⋙ totalOnInjectives F
  have hR (X : J) (a n : ℤ) (ha : a < q) (hn : a + p < n) :
      IsZero ((H E n).obj ((totalOnInjectives G).obj ((S D a).obj ((H D a).obj (U.obj X))))) :=
    (hG X a (n - a) ha (by lia)).of_iso
      ((shiftedSingleCohomology (totalOnInjectives G) a n).app ((H D a).obj (U.obj X)))
  let e : L ⋙ totalOnInjectives (F ⋙ G) ⋙ H E (q + p) ≅
      U ⋙ totalOnInjectives G ⋙ H E (q + p) :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (totalOnInjectivesCompIso F G) _) ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm
  have he : q + p - q = p := by lia
  exact e ≪≫ topDegreeIso_of_cohomologyBounds (totalOnInjectives G) p q U hF hR ≪≫
    Functor.isoWhiskerLeft _ (shiftedSingleCohomology (totalOnInjectives G) q (q + p)) ≪≫
    eqToIso (by rw [he]) ≪≫ Functor.isoWhiskerRight (Functor.associator _ _ _) _

/-- In the sum of the two upper cohomological degrees there is a
natural isomorphism between the cohomology of the total composition
and the composition of the two top cohomology functors. -/
def compositionTopCohomologyIso (q p : ℤ)
    (hF : ∀ X : C, ∀ n : ℤ, q < n →
      IsZero ((S C 0 ⋙ totalOnInjectives F ⋙ H D n).obj X))
    (hG : ∀ X : D, ∀ n : ℤ, p < n →
      IsZero ((S D 0 ⋙ totalOnInjectives G ⋙ H E n).obj X)) :
    S C 0 ⋙ totalOnInjectives (F ⋙ G) ⋙ H E (q + p) ≅
      (S C 0 ⋙ totalOnInjectives F ⋙ H D q) ⋙
        (S D 0 ⋙ totalOnInjectives G ⋙ H E p) := by
  let U := S C 0 ⋙ totalOnInjectives F
  have hU (X : C) : (U.obj X).IsLE q := by
    rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    exact hF X
  exact compositionTopCohomologyIso_of_cohomologyBounds F G (S C 0) q p hU
    (fun X a m _ hm ↦ hG ((H D a).obj (U.obj X)) m hm)

end ClassicalFPP.RightDerived
