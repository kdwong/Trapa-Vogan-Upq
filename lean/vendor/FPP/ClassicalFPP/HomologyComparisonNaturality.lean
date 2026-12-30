import ClassicalFPP.RightDerivedProjection
import Mathlib.CategoryTheory.CommSq

noncomputable section
open CategoryTheory

namespace ClassicalFPP
variable {A B M : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* M] [Abelian M] {ι : Type*} {s : ComplexShape ι}
  {Γ : A ⥤ B} [Γ.Additive] {F : B ⥤ M} {L : A ⥤ M}
  [F.Additive] [L.Additive] [F.PreservesHomology]
  {I I' : HomologicalComplex A s} (φ : I ⟶ I') (n : ι)

local notation "K" => Functor.obj (Functor.mapHomologicalComplex Γ s) I
local notation "K'" => Functor.obj (Functor.mapHomologicalComplex Γ s) I'

/-- The comparison with homology commutes with a morphism of coefficient
complexes and the corresponding morphism on their homology. -/
theorem homologyComparisonIso_map {Y Y' : B} (f : Y ⟶ Y')
    (e : Y ≅ (K).homology n) (e' : Y' ≅ (K').homology n)
    (η : Γ ⋙ F ≅ L)
    (hf : f ≫ e'.hom = e.hom ≫
      HomologicalComplex.homologyMap ((Γ.mapHomologicalComplex s).map φ) n) :
    F.map f ≫ (homologyComparisonIso I' n e' η).hom =
      (homologyComparisonIso I n e η).hom ≫
        HomologicalComplex.homologyMap ((L.mapHomologicalComplex s).map φ) n := by
  let a := (Γ.mapHomologicalComplex s).map φ
  let b := (F.mapHomologicalComplex s).map a
  let c := (L.mapHomologicalComplex s).map φ
  let E := (Functor.mapHomologicalComplexCompIso η s).app I
  let E' := (Functor.mapHomologicalComplexCompIso η s).app I'
  have h₁ : F.map f ≫ F.map e'.hom =
      F.map e.hom ≫ F.map (HomologicalComplex.homologyMap a n) := by
    rw [← F.map_comp, hf, F.map_comp]
  have h₂ : F.map (HomologicalComplex.homologyMap a n) ≫
      ((K').sc n |>.mapHomologyIso F).inv =
        ((K).sc n |>.mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap b n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor B s n).map a) F
  have h₃ : HomologicalComplex.homologyMap b n ≫
      HomologicalComplex.homologyMap E'.hom n =
        HomologicalComplex.homologyMap E.hom n ≫ HomologicalComplex.homologyMap c n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun q ↦ HomologicalComplex.homologyMap q n)
      ((Functor.mapHomologicalComplexCompIso η s).hom.naturality φ)
  change F.map f ≫ F.map e'.hom ≫ ((K').sc n |>.mapHomologyIso F).inv ≫
      HomologicalComplex.homologyMap E'.hom n =
    (F.map e.hom ≫ ((K).sc n |>.mapHomologyIso F).inv ≫
      HomologicalComplex.homologyMap E.hom n) ≫ HomologicalComplex.homologyMap c n
  exact ((CommSq.mk h₁).vert_comp ((CommSq.mk h₂).vert_comp (CommSq.mk h₃))).w

end ClassicalFPP
