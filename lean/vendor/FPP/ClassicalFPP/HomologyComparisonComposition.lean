import ClassicalFPP.HomologyComparisonNaturality
import ClassicalFPP.MapHomologyComposition

noncomputable section
open CategoryTheory

namespace ClassicalFPP

attribute [local instance] preservesHomology_comp

variable {C D C' D' M : Type*}
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  [Category* C'] [Abelian C'] [Category* D'] [Abelian D']
  [Category* M] [Abelian M] {ι : Type*} {s : ComplexShape ι}
  {Γ : C ⥤ D} {Γ' : C' ⥤ D'} {A : D ⥤ D'} {B : C ⥤ C'}
  {F : D' ⥤ M} {L : C' ⥤ M}
  [Γ.Additive] [Γ'.Additive] [A.Additive] [B.Additive] [F.Additive] [L.Additive]
  [A.PreservesHomology] [F.PreservesHomology]
  (I : HomologicalComplex C s) (n : ι)

local notation "J" => Functor.obj (Functor.mapHomologicalComplex B s) I
local notation "K" => Functor.obj (Functor.mapHomologicalComplex Γ s) I
local notation "K'" => Functor.obj (Functor.mapHomologicalComplex Γ' s) (J)

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two successive homology comparisons agree with the comparison for the composite functors. -/
theorem homologyComparisonIso_comp {Y : D} {Y' : D'} (e : Y ≅ (K).homology n)
    (e' : Y' ≅ (K').homology n) (η : Γ ⋙ A ≅ B ⋙ Γ') (τ : Γ' ⋙ F ≅ L) :
    F.map ((homologyComparisonIso I n e η).hom ≫ e'.inv) ≫
        (homologyComparisonIso (J) n e' τ).hom =
      (homologyComparisonIso I n e
        ((Functor.associator Γ A F).symm ≪≫ Functor.isoWhiskerRight η F ≪≫
          Functor.associator B Γ' F ≪≫ Functor.isoWhiskerLeft B τ)).hom := by
  let K₀ := (A.mapHomologicalComplex s).obj (K)
  let α : K₀ ≅ (K') := (Functor.mapHomologicalComplexCompIso η s).app I
  let β := (Functor.mapHomologicalComplexCompIso τ s).app (J)
  let a := ((K).sc n).mapHomologyIso A
  let b := (K₀.sc n).mapHomologyIso F
  let c := ((K').sc n).mapHomologyIso F
  let d := ((K).sc n).mapHomologyIso (A ⋙ F)
  have hm : d.hom = b.hom ≫ F.map a.hom := mapHomologyIso_comp_hom ((K).sc n) A F
  have hm' : F.map a.inv ≫ b.inv = d.inv := by
    apply (cancel_epi d.hom).mp
    let aF := F.mapIso a
    calc
      _ = (b.hom ≫ aF.hom) ≫ aF.inv ≫ b.inv :=
        congrArg (· ≫ F.map a.inv ≫ b.inv) hm
      _ = 𝟙 _ := by rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      _ = _ := d.hom_inv_id.symm
  have hn : F.map (HomologicalComplex.homologyMap α.hom n) ≫ c.inv =
      b.inv ≫ HomologicalComplex.homologyMap ((F.mapHomologicalComplex s).map α.hom) n :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor D' s n).map α.hom) F
  let γ := ((Functor.associator Γ A F).symm ≪≫ Functor.isoWhiskerRight η F ≪≫
    Functor.associator B Γ' F ≪≫ Functor.isoWhiskerLeft B τ)
  have hγ : ((F.mapHomologicalComplex s).map α.hom) ≫ β.hom =
      ((Functor.mapHomologicalComplexCompIso γ s).app I).hom := by
    apply HomologicalComplex.hom_ext
    intro j
    change F.map (η.hom.app (I.X j)) ≫ τ.hom.app (B.obj (I.X j)) = γ.hom.app (I.X j)
    simp [γ]
  have hγH := (HomologicalComplex.homologyMap_comp ((F.mapHomologicalComplex s).map α.hom)
    β.hom n).symm.trans (congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hγ)
  change F.map ((A.map e.hom ≫ a.inv ≫ HomologicalComplex.homologyMap α.hom n) ≫ e'.inv) ≫
        F.map e'.hom ≫ c.inv ≫ HomologicalComplex.homologyMap β.hom n =
      F.map (A.map e.hom) ≫ d.inv ≫
        HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso γ s).app I).hom n
  let eF := F.mapIso e'
  have hc : eF.inv ≫ eF.hom ≫ c.inv = c.inv := eF.inv_hom_id_assoc _
  have hfinal : F.map a.inv ≫ F.map (HomologicalComplex.homologyMap α.hom n) ≫
      c.inv ≫ HomologicalComplex.homologyMap β.hom n =
    d.inv ≫ HomologicalComplex.homologyMap ((Functor.mapHomologicalComplexCompIso γ s).app I).hom n := by
    rw [reassoc_of% hn, ← Category.assoc (F.map a.inv) b.inv, hm', hγH]
  simp only [Functor.map_comp, Category.assoc]
  change F.map (A.map e.hom) ≫ F.map a.inv ≫ F.map (HomologicalComplex.homologyMap α.hom n) ≫
    eF.inv ≫ eF.hom ≫ c.inv ≫ HomologicalComplex.homologyMap β.hom n = _
  rw [reassoc_of% hc, hfinal]

end ClassicalFPP
