import ClassicalFPP.HomologyComparisonComposition
import ClassicalFPP.ResolutionExtensionComparison

noncomputable section

open CategoryTheory

namespace ClassicalFPP.RightDerived

section Projections

variable {C D C' D' : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [Category C'] [Abelian C'] [Category D'] [Abelian D']
  [EnoughInjectives C] [EnoughInjectives C']
  {Γ : C ⥤ D} {Γ' : C' ⥤ D'} {A : D ⥤ D'} {B : C ⥤ C'}
  [Γ.Additive] [Γ'.Additive] [A.Additive] [B.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [B.PreservesInjectiveObjects]
  (e : Γ ⋙ A ≅ B ⋙ Γ') {Y : C} (I : InjectiveResolution Y) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- The natural derived projection has the same component when computed on any
prescribed injective resolution. -/
theorem projectionIso_hom_app_eq :
    (projectionIso Γ A B e n).hom.app Y = (projectionIsoObj Γ A B e n I).hom := by
  have h := projectionIsoObj_naturality Γ A B e n (𝟙 Y) (InjectiveResolution.of Y) I
  have hl : A.map ((Γ.rightDerived n).map (𝟙 Y)) = 𝟙 _ :=
    (congrArg A.map ((Γ.rightDerived n).map_id Y)).trans (A.map_id _)
  have hr : (Γ'.rightDerived n).map (B.map (𝟙 Y)) = 𝟙 _ :=
    (congrArg (Γ'.rightDerived n).map (B.map_id Y)).trans ((Γ'.rightDerived n).map_id _)
  rw [hl, hr, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- A derived projection is the homology comparison followed by the inverse
of the chosen resolution comparison on its target. -/
theorem projectionIsoObj_hom_factor :
    (projectionIsoObj Γ A B e n I).hom =
      (homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ n) e).hom ≫
        ((mapInjectiveResolution B I).isoRightDerivedObj Γ' n).inv := by
  let a := A.mapIso (I.isoRightDerivedObj Γ n)
  let b := ((((Γ.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).sc n).mapHomologyIso A).symm
  let c := HomologicalComplex.homologyMapIso
    ((Functor.mapHomologicalComplexCompIso e (.up ℕ)).app I.cocomplex) n
  let d := ((mapInjectiveResolution B I).isoRightDerivedObj Γ' n).symm
  change a.hom ≫ b.hom ≫ c.hom ≫ d.hom = (a.hom ≫ b.hom ≫ c.hom) ≫ d.hom
  exact (congrArg (a.hom ≫ ·) (Category.assoc b.hom c.hom d.hom).symm).trans
    (Category.assoc a.hom (b.hom ≫ c.hom) d.hom).symm

end Projections

section Composition

variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category C₀] [Abelian C₀] [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [Category D₀] [Abelian D₀] [Category D₁] [Abelian D₁] [Category D₂] [Abelian D₂]
  [EnoughInjectives C₀] [EnoughInjectives C₁] [EnoughInjectives C₂]
  {Γ₀ : C₀ ⥤ D₀} {Γ₁ : C₁ ⥤ D₁} {Γ₂ : C₂ ⥤ D₂}
  {A : D₀ ⥤ D₁} {B : D₁ ⥤ D₂} {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₂}
  [Γ₀.Additive] [Γ₁.Additive] [Γ₂.Additive] [A.Additive] [B.Additive] [F.Additive] [G.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [F.PreservesHomology] [G.PreservesHomology]
  [F.PreservesInjectiveObjects] [G.PreservesInjectiveObjects]
  (p : Γ₀ ⋙ A ≅ F ⋙ Γ₁) (q : Γ₁ ⋙ B ≅ G ⋙ Γ₂)
  {X : C₀} (I : InjectiveResolution X) (n : ℕ)

attribute [local instance] preservesHomology_comp

set_option backward.isDefEq.respectTransparency false in
/-- Two successive right derived projections are computed by the combined
comparison on the original resolution and the twice-mapped resolution. -/
theorem projectionIsoObj_comp :
    B.map (projectionIsoObj Γ₀ A F p n I).hom ≫
        (projectionIsoObj Γ₁ B G q n (mapInjectiveResolution F I)).hom =
      (homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ₀ n)
        ((Functor.associator Γ₀ A B).symm ≪≫ Functor.isoWhiskerRight p B ≪≫
          Functor.associator F Γ₁ B ≪≫ Functor.isoWhiskerLeft F q)).hom ≫
        ((mapInjectiveResolution G (mapInjectiveResolution F I)).isoRightDerivedObj Γ₂ n).inv := by
  let J := mapInjectiveResolution F I
  let K := mapInjectiveResolution G J
  let e := I.isoRightDerivedObj Γ₀ n
  let e' := J.isoRightDerivedObj Γ₁ n
  have h := homologyComparisonIso_comp I.cocomplex n e e' p q
  rw [projectionIsoObj_hom_factor p I n, projectionIsoObj_hom_factor q J n]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (K.isoRightDerivedObj Γ₂ n).inv) h)

end Composition

section Resolutions

variable {C D D' E : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [Category D'] [Abelian D'] [Category E] [Abelian E]
  {F : C ⥤ D} {F' : C ⥤ D'} {G : D ⥤ E} {G' : D' ⥤ E}
  [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  [F'.Additive] [F'.PreservesHomology] [F'.PreservesInjectiveObjects]
  [G.Additive] [G.PreservesHomology] [G.PreservesInjectiveObjects]
  [G'.Additive] [G'.PreservesHomology] [G'.PreservesInjectiveObjects]
  (η : F ⋙ G ⟶ F' ⋙ G') {Y : C} (I : InjectiveResolution Y)

set_option backward.isDefEq.respectTransparency false in
/-- A natural transformation between two composite exact functors gives a
morphism between the two iterated images of an injective resolution. -/
def mapInjectiveResolutionCompHom :
    InjectiveResolution.Hom (mapInjectiveResolution G (mapInjectiveResolution F I))
      (mapInjectiveResolution G' (mapInjectiveResolution F' I)) (η.app Y) where
  hom := (NatTrans.mapHomologicalComplex η (.up ℕ)).app I.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    let J := mapInjectiveResolution G (mapInjectiveResolution F I)
    let J' := mapInjectiveResolution G' (mapInjectiveResolution F' I)
    change J.ι.f 0 ≫ η.app (I.cocomplex.X 0) =
      ((CochainComplex.single₀ E).map (η.app Y)).f 0 ≫ J'.ι.f 0
    have hJ : J.ι.f 0 = G.map (F.map (I.ι.f 0)) :=
      (mapInjectiveResolution_coaugmentation_zero G (mapInjectiveResolution F I)).trans
        (congrArg G.map (mapInjectiveResolution_coaugmentation_zero F I))
    have hJ' : J'.ι.f 0 = G'.map (F'.map (I.ι.f 0)) :=
      (mapInjectiveResolution_coaugmentation_zero G' (mapInjectiveResolution F' I)).trans
        (congrArg G'.map (mapInjectiveResolution_coaugmentation_zero F' I))
    rw [hJ, hJ', CochainComplex.single₀_map_f_zero]
    exact η.naturality (I.ι.f 0)

end Resolutions

section Squares

variable {C C₁ C₂ C' D D₁ D₂ D' : Type*}
  [Category C] [Abelian C] [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [Category C'] [Abelian C'] [Category D] [Abelian D] [Category D₁] [Abelian D₁]
  [Category D₂] [Abelian D₂] [Category D'] [Abelian D']
  [EnoughInjectives C] [EnoughInjectives C₁] [EnoughInjectives C₂] [EnoughInjectives C']
  {Γ : C ⥤ D} {Γ₁ : C₁ ⥤ D₁} {Γ₂ : C₂ ⥤ D₂} {Γ' : C' ⥤ D'}
  {A₁ : D ⥤ D₁} {A₂ : D ⥤ D₂} {B₁ : D₁ ⥤ D'} {B₂ : D₂ ⥤ D'}
  {F₁ : C ⥤ C₁} {F₂ : C ⥤ C₂} {G₁ : C₁ ⥤ C'} {G₂ : C₂ ⥤ C'}
  [Γ.Additive] [Γ₁.Additive] [Γ₂.Additive] [Γ'.Additive]
  [A₁.Additive] [A₂.Additive] [B₁.Additive] [B₂.Additive]
  [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
  [A₁.PreservesHomology] [A₂.PreservesHomology] [B₁.PreservesHomology] [B₂.PreservesHomology]
  [F₁.PreservesHomology] [F₂.PreservesHomology] [G₁.PreservesHomology] [G₂.PreservesHomology]
  [F₁.PreservesInjectiveObjects] [F₂.PreservesInjectiveObjects]
  [G₁.PreservesInjectiveObjects] [G₂.PreservesInjectiveObjects]
  (p₁ : Γ ⋙ A₁ ≅ F₁ ⋙ Γ₁) (p₂ : Γ ⋙ A₂ ≅ F₂ ⋙ Γ₂)
  (q₁ : Γ₁ ⋙ B₁ ≅ G₁ ⋙ Γ') (q₂ : Γ₂ ⋙ B₂ ≅ G₂ ⋙ Γ')
  (e : A₁ ⋙ B₁ ⟶ A₂ ⋙ B₂) (k : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂)

local notation "η₁" => Iso.symm (Functor.associator Γ A₁ B₁) ≪≫
  Functor.isoWhiskerRight p₁ B₁ ≪≫ Functor.associator F₁ Γ₁ B₁ ≪≫ Functor.isoWhiskerLeft F₁ q₁
local notation "η₂" => Iso.symm (Functor.associator Γ A₂ B₂) ≪≫
  Functor.isoWhiskerRight p₂ B₂ ≪≫ Functor.associator F₂ Γ₂ B₂ ≪≫ Functor.isoWhiskerLeft F₂ q₂

attribute [local instance] preservesHomology_comp

set_option backward.isDefEq.respectTransparency false in
/-- A commuting square of exact comparisons induces the corresponding square on
right derived objects, calculated by successive maps of a fixed resolution. -/
theorem projectionIsoObj_square
    (h : ∀ X, e.app (Γ.obj X) ≫ (η₂).hom.app X =
      (η₁).hom.app X ≫ Γ'.map (k.app X))
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (B₁.map (projectionIsoObj Γ A₁ F₁ p₁ n I).hom ≫
        (projectionIsoObj Γ₁ B₁ G₁ q₁ n (mapInjectiveResolution F₁ I)).hom) ≫
      (Γ'.rightDerived n).map (k.app X) =
    e.app ((Γ.rightDerived n).obj X) ≫
      (B₂.map (projectionIsoObj Γ A₂ F₂ p₂ n I).hom ≫
        (projectionIsoObj Γ₂ B₂ G₂ q₂ n (mapInjectiveResolution F₂ I)).hom) := by
  let J₁ := mapInjectiveResolution G₁ (mapInjectiveResolution F₁ I)
  let J₂ := mapInjectiveResolution G₂ (mapInjectiveResolution F₂ I)
  let ψ := mapInjectiveResolutionCompHom k I
  let k' := Functor.whiskerRight k Γ'
  let δ := HomologicalComplex.homologyMap
    (((Γ').mapHomologicalComplex (.up ℕ)).map ψ.hom) n
  let b₁ := J₁.isoRightDerivedObj Γ' n
  let b₂ := J₂.isoRightDerivedObj Γ' n
  have hψ : J₁.ι.f 0 ≫ ψ.hom.f 0 = k.app X ≫ J₂.ι.f 0 :=
    ψ.ι_f_zero_comp_hom_f_zero.trans
      (congrArg (· ≫ J₂.ι.f 0) (CochainComplex.single₀_map_f_zero (k.app X)))
  have hδ : b₁.inv ≫ (Γ'.rightDerived n).map (k.app X) = δ ≫ b₂.inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality (k.app X)
      J₁ J₂ ψ.hom hψ Γ' n
  have hδ' : HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex k' (.up ℕ)).app I.cocomplex) n = δ := rfl
  let m₁ := homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ n) (η₁)
  let m₂ := homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ n) (η₂)
  have hn : e.app ((Γ.rightDerived n).obj X) ≫ m₂.hom = m₁.hom ≫ δ :=
    (homologyComparisonIso_naturality I.cocomplex n
      (I.isoRightDerivedObj Γ n) (η₂) (η₁) e k' h).trans (congrArg (m₁.hom ≫ ·) hδ')
  rw [projectionIsoObj_comp p₁ q₁, projectionIsoObj_comp p₂ q₂]
  change (m₁.hom ≫ b₁.inv) ≫ _ = e.app ((Γ.rightDerived n).obj X) ≫ (m₂.hom ≫ b₂.inv)
  rw [Category.assoc, hδ, ← Category.assoc m₁.hom, ← hn, Category.assoc]

end Squares

end ClassicalFPP.RightDerived
