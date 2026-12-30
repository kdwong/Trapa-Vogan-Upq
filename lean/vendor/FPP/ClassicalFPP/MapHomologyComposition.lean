import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP

/-- A composite of homology-preserving functors preserves homology. -/
theorem preservesHomology_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
    (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (G : B ⥤ C) [G.PreservesZeroMorphisms] [G.PreservesHomology] :
    (F ⋙ G).PreservesHomology := by
  let e {X Y : A} (f : X ⟶ Y) : parallelPair f 0 ⋙ F ≅ parallelPair (F.map f) 0 :=
    diagramIsoParallelPair _ ≪≫ parallelPair.eqOfHomEq rfl (F.map_zero X Y)
  constructor
  · intro X Y f
    let _ := Functor.PreservesHomology.preservesKernel (F := F) f
    let _ := Functor.PreservesHomology.preservesKernel (F := G) (F.map f)
    let _ : PreservesLimit (parallelPair f 0 ⋙ F) G := preservesLimit_of_iso_diagram G (e f).symm
    infer_instance
  · intro X Y f
    let _ := Functor.PreservesHomology.preservesCokernel (F := F) f
    let _ := Functor.PreservesHomology.preservesCokernel (F := G) (F.map f)
    let _ : PreservesColimit (parallelPair f 0 ⋙ F) G := preservesColimit_of_iso_diagram G (e f).symm
    infer_instance

attribute [local instance] preservesHomology_comp

private theorem leftHomologyDataIso_hom {A : Type*} [Category* A] [HasZeroMorphisms A]
    (S : ShortComplex A) [S.HasHomology] (h : S.LeftHomologyData) :
    h.homologyIso.hom = ShortComplex.leftHomologyMap' (𝟙 S) S.homologyData.left h := by
  change ShortComplex.leftHomologyMap' (𝟙 S) S.homologyData.left S.leftHomologyData ≫
    ShortComplex.leftHomologyMap' (𝟙 S) S.leftHomologyData h = _
  exact (ShortComplex.leftHomologyMap'_comp _ _ _ _ _).symm.trans
    (congrArg (fun f ↦ ShortComplex.leftHomologyMap' f S.homologyData.left h) (Category.comp_id _))

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C]
  (S : ShortComplex A) [S.HasHomology]
  (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology]
  (G : B ⥤ C) [G.PreservesZeroMorphisms] [G.PreservesHomology]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical homology comparison for two successive exact functors is the composite
of their respective homology comparisons. -/
theorem mapHomologyIso_comp_hom :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  let h := S.homologyData.left
  let k := (S.map F).homologyData.left
  let L := (S.map F).map G
  let l := L.homologyData.left
  let i : ShortComplex.LeftHomologyMapData (𝟙 L) ((h.map F).map G) (h.map (F ⋙ G)) :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := (Category.id_comp _).trans (Category.comp_id _).symm
      commf' := by
        change ((h.map F).map G).f' ≫ 𝟙 _ = 𝟙 _ ≫ (h.map (F ⋙ G)).f'
        rw [Category.comp_id, Category.id_comp, ShortComplex.LeftHomologyData.map_f',
          ShortComplex.LeftHomologyData.map_f', ShortComplex.LeftHomologyData.map_f']
        rfl
      commπ := (Category.comp_id _).trans (Category.id_comp _).symm }
  have hi := i.leftHomologyMap'_eq
  have hf : G.map (S.mapHomologyIso F).hom =
      ShortComplex.leftHomologyMap' (𝟙 L) (k.map G) ((h.map F).map G) := by
    have hF := congrArg G.map (leftHomologyDataIso_hom (S.map F) (h.map F))
    exact hF.trans ((ShortComplex.LeftHomologyData.map_leftHomologyMap' (𝟙 (S.map F))
      k (h.map F) G).trans (congrArg
        (fun f : L ⟶ L ↦ ShortComplex.leftHomologyMap' f (k.map G) ((h.map F).map G))
        (G.mapShortComplex.map_id (S.map F))))
  have he := ShortComplex.leftHomologyMap'_comp (𝟙 L) (𝟙 L) l ((h.map F).map G) (h.map (F ⋙ G))
  rw [Category.comp_id, hi] at he
  change _ = _ ≫ 𝟙 _ at he
  rw [Category.comp_id] at he
  calc
    _ = ShortComplex.leftHomologyMap' (𝟙 L) l (h.map (F ⋙ G)) :=
      leftHomologyDataIso_hom L (h.map (F ⋙ G))
    _ = ShortComplex.leftHomologyMap' (𝟙 L) l ((h.map F).map G) := he
    _ = ShortComplex.leftHomologyMap' (𝟙 L) l (k.map G) ≫
        ShortComplex.leftHomologyMap' (𝟙 L) (k.map G) ((h.map F).map G) :=
      (congrArg (fun f ↦ ShortComplex.leftHomologyMap' f l ((h.map F).map G))
        (Category.comp_id (𝟙 L))).symm.trans (ShortComplex.leftHomologyMap'_comp _ _ _ _ _)
    _ = _ := congrArg₂ (· ≫ ·) (leftHomologyDataIso_hom L (k.map G)).symm hf.symm

end ClassicalFPP
