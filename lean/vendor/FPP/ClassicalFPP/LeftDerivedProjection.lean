import ClassicalFPP.RightDerivedProjection
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

noncomputable section

open CategoryTheory

namespace ClassicalFPP.LeftDerived

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
  (F : C ⥤ D) (A : D ⥤ D') (B : C ⥤ C') {F' : C' ⥤ D'}
  [F.Additive] [A.Additive] [B.Additive] [F'.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [B.PreservesProjectiveObjects]

local notation "shape" => ComplexShape.down ℕ

section MappedResolution

variable {L L' : C ⥤ D} [L.Additive] [L'.Additive]
  [L.PreservesHomology] [L'.PreservesHomology]
  [L.PreservesProjectiveObjects] [L'.PreservesProjectiveObjects]

private theorem mapProjectiveResolution_π_zero (G : C ⥤ D) [G.Additive]
    [G.PreservesHomology] [G.PreservesProjectiveObjects] {X : C} (P : ProjectiveResolution X) :
    (G.mapProjectiveResolution P).π.f 0 = G.map (P.π.f 0) := by
  let π : P.complex.X 0 ⟶ X := P.π.f 0
  change G.map π ≫ ((HomologicalComplex.singleMapHomologicalComplex G shape 0).hom.app X).f 0 =
    G.map π
  simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv]
  change G.map π ≫ G.map (𝟙 X) ≫ 𝟙 (G.obj X) = G.map π
  rw [Category.comp_id]
  exact (G.map_comp π (𝟙 X)).symm.trans (congrArg G.map (Category.comp_id π))

/-- A natural transformation lifts to the projective resolutions obtained by applying
the two functors to a common projective resolution. -/
def mapProjectiveResolutionHom {X : C} (P : ProjectiveResolution X) (η : L ⟶ L') :
    ProjectiveResolution.Hom (L.mapProjectiveResolution P) (L'.mapProjectiveResolution P)
      (η.app X) where
  hom := (NatTrans.mapHomologicalComplex η shape).app P.complex
  hom_f_zero_comp_π_f_zero := by
    change η.app (P.complex.X 0) ≫ (L'.mapProjectiveResolution P).π.f 0 =
      (L.mapProjectiveResolution P).π.f 0 ≫ ((ChainComplex.single₀ D).map (η.app X)).f 0
    rw [mapProjectiveResolution_π_zero, mapProjectiveResolution_π_zero, ChainComplex.single₀_map_f_zero]
    exact (η.naturality (P.π.f 0)).symm

set_option backward.isDefEq.respectTransparency false in
/-- An exact functor preserving projectives carries a morphism of projective
resolutions to a morphism of their images. -/
def mapResolutionHom (G : C ⥤ D) [G.Additive]
    [G.PreservesHomology] [G.PreservesProjectiveObjects]
    {X Y : C} (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ : ProjectiveResolution.Hom P Q f) :
    ProjectiveResolution.Hom (G.mapProjectiveResolution P) (G.mapProjectiveResolution Q)
      (G.map f) where
  hom := (G.mapHomologicalComplex shape).map φ.hom
  hom_f_zero_comp_π_f_zero := by
    rw [mapProjectiveResolution_π_zero, mapProjectiveResolution_π_zero,
      ChainComplex.single₀_map_f_zero]
    change G.map (φ.hom.f 0) ≫ G.map (Q.π.f 0) = G.map (P.π.f 0) ≫ G.map f
    have hφ : φ.hom.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f :=
      (φ.hom_f_zero_comp_π_f_zero.trans
        (congrArg (fun a : X ⟶ Y ↦ P.π.f 0 ≫ a) (ChainComplex.single₀_map_f_zero f)))
    exact (G.map_comp (φ.hom.f 0) (Q.π.f 0)).symm.trans
      ((congrArg G.map hφ).trans (G.map_comp (P.π.f 0) f))


end MappedResolution

private theorem mapResolution_lift_commutes {X Y : C} (f : X ⟶ Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    (B.mapHomologicalComplex shape).map (ProjectiveResolution.lift f P Q) ≫
      (B.mapProjectiveResolution Q).π =
    (B.mapProjectiveResolution P).π ≫ (ChainComplex.single₀ C').map (B.map f) := by
  let e := HomologicalComplex.singleMapHomologicalComplex B shape 0
  let Bc := B.mapHomologicalComplex shape
  change Bc.map (ProjectiveResolution.lift f P Q) ≫ (Bc.map Q.π ≫ e.hom.app Y) =
    (Bc.map P.π ≫ e.hom.app X) ≫ (ChainComplex.single₀ C').map (B.map f)
  have he : Bc.map ((ChainComplex.single₀ C).map f) ≫ e.hom.app Y =
      e.hom.app X ≫ (ChainComplex.single₀ C').map (B.map f) := e.hom.naturality f
  rw [← Category.assoc, ← Functor.map_comp, ProjectiveResolution.lift_commutes, Functor.map_comp,
    Category.assoc, he, Category.assoc]

variable [EnoughProjectives C] [EnoughProjectives C'] (η : F ⋙ A ≅ B ⋙ F') (n : ℕ)

/-- Comparison on left derived objects computed using a prescribed projective resolution. -/
def projectionIsoObj {X : C} (P : ProjectiveResolution X) :
    A.obj ((F.leftDerived n).obj X) ≅ (F'.leftDerived n).obj (B.obj X) :=
  A.mapIso (P.isoLeftDerivedObj F n) ≪≫
    ((((F.mapHomologicalComplex shape).obj P.complex).sc n).mapHomologyIso A).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((Functor.mapHomologicalComplexCompIso η shape).app P.complex) n ≪≫
    ((B.mapProjectiveResolution P).isoLeftDerivedObj F' n).symm

set_option backward.isDefEq.respectTransparency false in
private theorem projectionIsoObj_naturality {X Y : C} (f : X ⟶ Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y) :
    A.map ((F.leftDerived n).map f) ≫ (projectionIsoObj F A B η n Q).hom =
      (projectionIsoObj F A B η n P).hom ≫ (F'.leftDerived n).map (B.map f) := by
  let Fc := F.mapHomologicalComplex shape
  let Bc := B.mapHomologicalComplex shape
  let F'c := F'.mapHomologicalComplex shape
  let HD := HomologicalComplex.homologyFunctor D shape n
  let HD' := HomologicalComplex.homologyFunctor D' shape n
  let E := Functor.mapHomologicalComplexCompIso η shape
  let P₀ := B.mapProjectiveResolution P
  let Q₀ := B.mapProjectiveResolution Q
  let φ := ProjectiveResolution.lift f P Q
  have hz : (Bc.map φ).f 0 ≫ Q₀.π.f 0 = P₀.π.f 0 ≫ B.map f := by
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using
      HomologicalComplex.congr_hom (mapResolution_lift_commutes B f P Q) 0
  have hP := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ
    (ProjectiveResolution.lift_commutes_zero f P Q) F n
  have hQ := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (B.map f) P₀ Q₀ (Bc.map φ) hz F' n
  have hA := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor D shape n).map (Fc.map φ)) A
  change A.map (HD.map (Fc.map φ)) ≫ (((Fc.obj Q.complex).sc n).mapHomologyIso A).inv =
    (((Fc.obj P.complex).sc n).mapHomologyIso A).inv ≫
      HD'.map ((A.mapHomologicalComplex shape).map (Fc.map φ)) at hA
  have hE := congrArg (fun k ↦ HD'.map k) (E.hom.naturality φ)
  simp only [Functor.map_comp, Functor.comp_map] at hE
  change HD'.map ((A.mapHomologicalComplex shape).map (Fc.map φ)) ≫ HD'.map (E.hom.app Q.complex) =
    HD'.map (E.hom.app P.complex) ≫ HD'.map (F'c.map (Bc.map φ)) at hE
  simp only [Functor.comp_map] at hP hQ
  change A.map ((F.leftDerived n).map f) ≫ A.map (Q.isoLeftDerivedObj F n).hom ≫
      (((Fc.obj Q.complex).sc n).mapHomologyIso A).inv ≫
      HD'.map (E.hom.app Q.complex) ≫ (Q₀.isoLeftDerivedObj F' n).inv =
    (A.map (P.isoLeftDerivedObj F n).hom ≫
      (((Fc.obj P.complex).sc n).mapHomologyIso A).inv ≫
      HD'.map (E.hom.app P.complex) ≫ (P₀.isoLeftDerivedObj F' n).inv) ≫
      (F'.leftDerived n).map (B.map f)
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc A, hP, Functor.map_comp, Category.assoc,
    (reassoc_of% hA), (reassoc_of% hE), hQ]

/-- An additive functor comparison passes to the left derived functors when the
comparison functors are exact and the source comparison preserves projectives. -/
def projectionIso : F.leftDerived n ⋙ A ≅ B ⋙ F'.leftDerived n :=
  NatIso.ofComponents (fun X ↦ projectionIsoObj F A B η n (ProjectiveResolution.of X))
    (fun f ↦ projectionIsoObj_naturality F A B η n f _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The derived comparison can be computed on any prescribed projective resolution. -/
theorem projectionIso_hom_app_eq {X : C} (P : ProjectiveResolution X) :
    (projectionIso F A B η n).hom.app X = (projectionIsoObj F A B η n P).hom := by
  have h := projectionIsoObj_naturality F A B η n (𝟙 X) (ProjectiveResolution.of X) P
  have hl : A.map ((F.leftDerived n).map (𝟙 X)) = 𝟙 _ :=
    (congrArg A.map ((F.leftDerived n).map_id X)).trans (A.map_id _)
  have hr : (F'.leftDerived n).map (B.map (𝟙 X)) = 𝟙 _ :=
    (congrArg (F'.leftDerived n).map (B.map_id X)).trans ((F'.leftDerived n).map_id _)
  rw [hl, hr, Category.id_comp, Category.comp_id] at h
  exact h.symm

section Evaluation

variable {C₀ D₀ : Type*} [Category* C₀] [Category* D₀] [Abelian C₀] [Abelian D₀]
  (L : C₀ ⥤ D₀) (T : D₀ ⥤ D₀) (S : C₀ ⥤ C₀)
  [L.Additive] [T.Additive] [S.Additive]
  [T.PreservesHomology] [S.PreservesHomology] [S.PreservesProjectiveObjects]
  [EnoughProjectives C₀] (η : L ⋙ T ≅ S ⋙ L) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- A natural evaluation commuting with the ordinary projection isomorphism
also commutes with the projection isomorphism on left derived objects. -/
theorem projectionIsoObj_app_compatibility (μ : T ⟶ 𝟭 D₀) (ν : S ⟶ 𝟭 C₀)
    (h : ∀ X, η.hom.app X ≫ L.map (ν.app X) = μ.app (L.obj X))
    {X : C₀} (P : ProjectiveResolution X) :
    (projectionIsoObj L T S η n P).hom ≫ (L.leftDerived n).map (ν.app X) =
      μ.app ((L.leftDerived n).obj X) := by
  let Lc := L.mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor D₀ shape n
  let K := Lc.obj P.complex
  let J := S.mapProjectiveResolution P
  let E := (Functor.mapHomologicalComplexCompIso η shape).app P.complex
  let νc : J.complex ⟶ P.complex :=
    { f := fun i ↦ ν.app (P.complex.X i)
      comm' := fun i j _ ↦ (ν.naturality (P.complex.d i j)).symm }
  have hνzero : νc.f 0 ≫ P.π.f 0 = J.π.f 0 ≫ ν.app X := by
    rw [mapProjectiveResolution_π_zero]
    exact (ν.naturality (P.π.f 0)).symm
  let μc : (T.mapHomologicalComplex shape).obj K ⟶ K :=
    { f := fun i ↦ μ.app (K.X i)
      comm' := fun i j _ ↦ (μ.naturality (K.d i j)).symm }
  have hc : E.hom ≫ Lc.map νc = μc :=
    HomologicalComplex.hom_ext _ _ fun i ↦ h (P.complex.X i)
  have hμH : ((K.sc n).mapHomologyIso T).inv ≫ H.map μc = μ.app (H.obj K) := by
    change ((K.sc n).mapHomologyIso T).inv ≫
      ShortComplex.homologyMap ((K.sc n).mapNatTrans μ) = μ.app ((K.sc n).homology)
    let W := K.sc n
    let e : W.homology ≅ W.homology := W.mapHomologyIso (𝟭 D₀)
    let m : T.obj W.homology ⟶ W.homology := μ.app W.homology
    let L₀ := W.mapHomologyIso T
    have he : e.hom = 𝟙 _ := RightDerived.mapHomologyIso_id_hom (K.sc n)
    have hi : e.inv = 𝟙 _ := by
      have h₀ := e.hom_inv_id
      rwa [he, Category.id_comp] at h₀
    have hs : ShortComplex.homologyMap (W.mapNatTrans μ) = L₀.hom ≫ m ≫ e.inv :=
      ShortComplex.homologyMap_mapNatTrans W μ
    calc
      _ = L₀.inv ≫ L₀.hom ≫ m ≫ e.inv :=
        congrArg (fun f : (W.map T).homology ⟶ W.homology ↦ L₀.inv ≫ f) hs
      _ = _ := by rw [hi, Category.comp_id, Iso.inv_hom_id_assoc]
  have hμ := μ.naturality (P.isoLeftDerivedObj L n).hom
  change T.map (P.isoLeftDerivedObj L n).hom ≫ μ.app (H.obj K) =
    μ.app ((L.leftDerived n).obj X) ≫ (P.isoLeftDerivedObj L n).hom at hμ
  have hP := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (ν.app X) J P νc hνzero L n
  change (J.isoLeftDerivedObj L n).inv ≫ (L.leftDerived n).map (ν.app X) =
    H.map (Lc.map νc) ≫ (P.isoLeftDerivedObj L n).inv at hP
  change (T.map (P.isoLeftDerivedObj L n).hom ≫ ((K.sc n).mapHomologyIso T).inv ≫
    H.map E.hom ≫ (J.isoLeftDerivedObj L n).inv) ≫ (L.leftDerived n).map (ν.app X) = _
  simp only [Category.assoc]
  rw [hP, ← Category.assoc (H.map E.hom) (H.map (Lc.map νc)),
    ← H.map_comp, hc, (reassoc_of% hμH)]
  rw [← Category.assoc (T.map (P.isoLeftDerivedObj L n).hom), hμ, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Evaluation

section TransposedEvaluation

variable {C₀ D₀ : Type*} [Category* C₀] [Category* D₀] [Abelian C₀] [Abelian D₀]
  (L : C₀ ⥤ D₀) (T : D₀ ⥤ D₀) (S : C₀ ⥤ C₀)
  [L.Additive] [T.Additive] [S.Additive]
  [T.PreservesHomology] [S.PreservesHomology] [S.PreservesProjectiveObjects]
  [EnoughProjectives C₀] (η : L ⋙ T ≅ S ⋙ L) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- The left derived projection commutes with a map into the tensor
coefficient whenever the ordinary projection does. -/
theorem projectionIsoObj_coevaluation_compatibility (μ : 𝟭 D₀ ⟶ T) (ν : 𝟭 C₀ ⟶ S)
    (h : ∀ X, μ.app (L.obj X) ≫ η.hom.app X = L.map (ν.app X))
    {X : C₀} (P : ProjectiveResolution X) :
    μ.app ((L.leftDerived n).obj X) ≫ (projectionIsoObj L T S η n P).hom =
      (L.leftDerived n).map (ν.app X) := by
  let Lc := L.mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor D₀ shape n
  let K := Lc.obj P.complex
  let J := S.mapProjectiveResolution P
  let E := Functor.mapHomologicalComplexCompIso η shape
  let νc : P.complex ⟶ J.complex :=
    { f := fun i ↦ ν.app (P.complex.X i)
      comm' := fun i j _ ↦ (ν.naturality (P.complex.d i j)).symm }
  have hνzero : νc.f 0 ≫ J.π.f 0 = P.π.f 0 ≫ ν.app X := by
    change ν.app (P.complex.X 0) ≫ (S.mapProjectiveResolution P).π.f 0 =
      P.π.f 0 ≫ ν.app X
    rw [mapProjectiveResolution_π_zero]
    exact (ν.naturality (P.π.f 0)).symm
  let μc : K ⟶ (T.mapHomologicalComplex shape).obj K :=
    { f := fun i ↦ μ.app (K.X i)
      comm' := fun i j _ ↦ (μ.naturality (K.d i j)).symm }
  have hc : μc ≫ E.hom.app P.complex = Lc.map νc :=
    HomologicalComplex.hom_ext _ _ fun i ↦ h (P.complex.X i)
  have hμH := ShortComplex.homologyMap_mapNatTrans (K.sc n) μ
  rw [RightDerived.mapHomologyIso_id_hom] at hμH
  have hμH' : μ.app (H.obj K) ≫ ((K.sc n).mapHomologyIso T).inv = H.map μc :=
    (hμH.trans (Category.id_comp (μ.app (K.sc n).homology ≫ ((K.sc n).mapHomologyIso T).inv))).symm
  have hμ := μ.naturality (P.isoLeftDerivedObj L n).hom
  change (P.isoLeftDerivedObj L n).hom ≫ μ.app (H.obj K) =
    μ.app ((L.leftDerived n).obj X) ≫ T.map (P.isoLeftDerivedObj L n).hom at hμ
  have hP := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (ν.app X) P J νc hνzero L n
  change (L.leftDerived n).map (ν.app X) ≫ (J.isoLeftDerivedObj L n).hom =
    (P.isoLeftDerivedObj L n).hom ≫ H.map (Lc.map νc) at hP
  rw [← cancel_mono (J.isoLeftDerivedObj L n).hom]
  change (μ.app ((L.leftDerived n).obj X) ≫ T.map (P.isoLeftDerivedObj L n).hom ≫
      ((K.sc n).mapHomologyIso T).inv ≫ H.map (E.hom.app P.complex) ≫
      (J.isoLeftDerivedObj L n).inv) ≫ (J.isoLeftDerivedObj L n).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← (reassoc_of% hμ), (reassoc_of% hμH'), ← H.map_comp, hc, hP]

end TransposedEvaluation

omit [EnoughProjectives C] in
/-- The augmentation in degree zero of a mapped projective resolution is the mapped augmentation. -/
theorem mapProjectiveResolution_augmentation_zero (G : C ⥤ D) [G.Additive]
    [G.PreservesHomology] [G.PreservesProjectiveObjects]
    {X : C} (J : ProjectiveResolution X) :
    (G.mapProjectiveResolution J).π.f 0 = G.map (J.π.f 0) :=
  mapProjectiveResolution_π_zero G J

end ClassicalFPP.LeftDerived
