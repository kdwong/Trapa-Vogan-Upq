import ClassicalFPP.HomologyComparisonComposition
import ClassicalFPP.LeftDerivedProjection

noncomputable section

open CategoryTheory

namespace ClassicalFPP.LeftDerived

section Projections

variable {C D C' D' : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [Category C'] [Abelian C'] [Category D'] [Abelian D']
  [EnoughProjectives C] [EnoughProjectives C']
  {F : C ⥤ D} {F' : C' ⥤ D'} {A : D ⥤ D'} {B : C ⥤ C'}
  [F.Additive] [F'.Additive] [A.Additive] [B.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [B.PreservesProjectiveObjects]
  (e : F ⋙ A ≅ B ⋙ F') {X : C} (J : ProjectiveResolution X) (n : ℕ)

/-- The derived projection factors through the homology comparison on a chosen resolution. -/
theorem projectionIsoObj_hom_factor :
    (projectionIsoObj F A B e n J).hom =
      (homologyComparisonIso J.complex n (J.isoLeftDerivedObj F n) e).hom ≫
        ((B.mapProjectiveResolution J).isoLeftDerivedObj F' n).inv := by
  let a := A.mapIso (J.isoLeftDerivedObj F n)
  let b := ((((F.mapHomologicalComplex (.down ℕ)).obj J.complex).sc n).mapHomologyIso A).symm
  let c := HomologicalComplex.homologyMapIso
    ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).app J.complex) n
  let d := ((B.mapProjectiveResolution J).isoLeftDerivedObj F' n).symm
  change a.hom ≫ b.hom ≫ c.hom ≫ d.hom = (a.hom ≫ b.hom ≫ c.hom) ≫ d.hom
  exact (congrArg (a.hom ≫ ·) (Category.assoc b.hom c.hom d.hom).symm).trans
    (Category.assoc a.hom (b.hom ≫ c.hom) d.hom).symm

end Projections

section Composition

variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category C₀] [Abelian C₀] [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [Category D₀] [Abelian D₀] [Category D₁] [Abelian D₁] [Category D₂] [Abelian D₂]
  [EnoughProjectives C₀] [EnoughProjectives C₁] [EnoughProjectives C₂]
  {L₀ : C₀ ⥤ D₀} {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  {A : D₀ ⥤ D₁} {B : D₁ ⥤ D₂} {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₂}
  [L₀.Additive] [L₁.Additive] [L₂.Additive] [A.Additive] [B.Additive] [F.Additive] [G.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [F.PreservesHomology] [G.PreservesHomology]
  [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
  (p : L₀ ⋙ A ≅ F ⋙ L₁) (q : L₁ ⋙ B ≅ G ⋙ L₂)
  {X : C₀} (J : ProjectiveResolution X) (n : ℕ)

attribute [local instance] preservesHomology_comp

set_option backward.isDefEq.respectTransparency false in
/-- Successive left derived projections are given by the combined comparison
on the initial and twice-mapped projective resolutions. -/
theorem projectionIsoObj_comp :
    B.map (projectionIsoObj L₀ A F p n J).hom ≫
        (projectionIsoObj L₁ B G q n (F.mapProjectiveResolution J)).hom =
      (homologyComparisonIso J.complex n (J.isoLeftDerivedObj L₀ n)
        ((Functor.associator L₀ A B).symm ≪≫ Functor.isoWhiskerRight p B ≪≫
          Functor.associator F L₁ B ≪≫ Functor.isoWhiskerLeft F q)).hom ≫
        ((G.mapProjectiveResolution (F.mapProjectiveResolution J)).isoLeftDerivedObj L₂ n).inv := by
  let J₁ := F.mapProjectiveResolution J
  let J₂ := G.mapProjectiveResolution J₁
  let e := J.isoLeftDerivedObj L₀ n
  let e' := J₁.isoLeftDerivedObj L₁ n
  have h := homologyComparisonIso_comp J.complex n e e' p q
  rw [projectionIsoObj_hom_factor p J n, projectionIsoObj_hom_factor q J₁ n]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (J₂.isoLeftDerivedObj L₂ n).inv) h)

end Composition

section Resolutions

variable {C D D' E : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [Category D'] [Abelian D'] [Category E] [Abelian E]
  {F : C ⥤ D} {F' : C ⥤ D'} {G : D ⥤ E} {G' : D' ⥤ E}
  [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
  [F'.Additive] [F'.PreservesHomology] [F'.PreservesProjectiveObjects]
  [G.Additive] [G.PreservesHomology] [G.PreservesProjectiveObjects]
  [G'.Additive] [G'.PreservesHomology] [G'.PreservesProjectiveObjects]
  (η : F ⋙ G ⟶ F' ⋙ G') {X : C} (J : ProjectiveResolution X)

set_option backward.isDefEq.respectTransparency false in
/-- A transformation of composite functors lifts to the iterated images of a
common projective resolution. -/
def mapProjectiveResolutionCompHom :
    ProjectiveResolution.Hom (G.mapProjectiveResolution (F.mapProjectiveResolution J))
      (G'.mapProjectiveResolution (F'.mapProjectiveResolution J)) (η.app X) where
  hom := (NatTrans.mapHomologicalComplex η (.down ℕ)).app J.complex
  hom_f_zero_comp_π_f_zero := by
    let K := G.mapProjectiveResolution (F.mapProjectiveResolution J)
    let K' := G'.mapProjectiveResolution (F'.mapProjectiveResolution J)
    change η.app (J.complex.X 0) ≫ K'.π.f 0 =
      K.π.f 0 ≫ ((ChainComplex.single₀ E).map (η.app X)).f 0
    have hK : K.π.f 0 = G.map (F.map (J.π.f 0)) :=
      (mapProjectiveResolution_augmentation_zero G (F.mapProjectiveResolution J)).trans
        (congrArg G.map (mapProjectiveResolution_augmentation_zero F J))
    have hK' : K'.π.f 0 = G'.map (F'.map (J.π.f 0)) :=
      (mapProjectiveResolution_augmentation_zero G' (F'.mapProjectiveResolution J)).trans
        (congrArg G'.map (mapProjectiveResolution_augmentation_zero F' J))
    rw [hK, hK', ChainComplex.single₀_map_f_zero]
    exact (η.naturality (J.π.f 0)).symm

end Resolutions

section Squares

variable {C C₁ C₂ C' D D₁ D₂ D' : Type*}
  [Category C] [Abelian C] [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [Category C'] [Abelian C'] [Category D] [Abelian D] [Category D₁] [Abelian D₁]
  [Category D₂] [Abelian D₂] [Category D'] [Abelian D']
  [EnoughProjectives C] [EnoughProjectives C₁] [EnoughProjectives C₂] [EnoughProjectives C']
  {L : C ⥤ D} {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L' : C' ⥤ D'}
  {A₁ : D ⥤ D₁} {A₂ : D ⥤ D₂} {B₁ : D₁ ⥤ D'} {B₂ : D₂ ⥤ D'}
  {F₁ : C ⥤ C₁} {F₂ : C ⥤ C₂} {G₁ : C₁ ⥤ C'} {G₂ : C₂ ⥤ C'}
  [L.Additive] [L₁.Additive] [L₂.Additive] [L'.Additive]
  [A₁.Additive] [A₂.Additive] [B₁.Additive] [B₂.Additive]
  [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
  [A₁.PreservesHomology] [A₂.PreservesHomology] [B₁.PreservesHomology] [B₂.PreservesHomology]
  [F₁.PreservesHomology] [F₂.PreservesHomology] [G₁.PreservesHomology] [G₂.PreservesHomology]
  [F₁.PreservesProjectiveObjects] [F₂.PreservesProjectiveObjects]
  [G₁.PreservesProjectiveObjects] [G₂.PreservesProjectiveObjects]
  (p₁ : L ⋙ A₁ ≅ F₁ ⋙ L₁) (p₂ : L ⋙ A₂ ≅ F₂ ⋙ L₂)
  (q₁ : L₁ ⋙ B₁ ≅ G₁ ⋙ L') (q₂ : L₂ ⋙ B₂ ≅ G₂ ⋙ L')
  (e : A₁ ⋙ B₁ ⟶ A₂ ⋙ B₂) (k : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂)

local notation "η₁" => Iso.symm (Functor.associator L A₁ B₁) ≪≫
  Functor.isoWhiskerRight p₁ B₁ ≪≫ Functor.associator F₁ L₁ B₁ ≪≫ Functor.isoWhiskerLeft F₁ q₁
local notation "η₂" => Iso.symm (Functor.associator L A₂ B₂) ≪≫
  Functor.isoWhiskerRight p₂ B₂ ≪≫ Functor.associator F₂ L₂ B₂ ≪≫ Functor.isoWhiskerLeft F₂ q₂

attribute [local instance] preservesHomology_comp

set_option backward.isDefEq.respectTransparency false in
/-- A commuting square of exact comparisons induces the corresponding square on
left derived objects, calculated by successive maps of a fixed resolution. -/
theorem projectionIsoObj_square
    (h : ∀ X, e.app (L.obj X) ≫ (η₂).hom.app X =
      (η₁).hom.app X ≫ L'.map (k.app X))
    {X : C} (J : ProjectiveResolution X) (n : ℕ) :
    (B₁.map (projectionIsoObj L A₁ F₁ p₁ n J).hom ≫
        (projectionIsoObj L₁ B₁ G₁ q₁ n (F₁.mapProjectiveResolution J)).hom) ≫
      (L'.leftDerived n).map (k.app X) =
    e.app ((L.leftDerived n).obj X) ≫
      (B₂.map (projectionIsoObj L A₂ F₂ p₂ n J).hom ≫
        (projectionIsoObj L₂ B₂ G₂ q₂ n (F₂.mapProjectiveResolution J)).hom) := by
  let K₁ := G₁.mapProjectiveResolution (F₁.mapProjectiveResolution J)
  let K₂ := G₂.mapProjectiveResolution (F₂.mapProjectiveResolution J)
  let ψ := mapProjectiveResolutionCompHom k J
  let k' := Functor.whiskerRight k L'
  let δ := HomologicalComplex.homologyMap
    (((L').mapHomologicalComplex (.down ℕ)).map ψ.hom) n
  let b₁ := K₁.isoLeftDerivedObj L' n
  let b₂ := K₂.isoLeftDerivedObj L' n
  have hψ : ψ.hom.f 0 ≫ K₂.π.f 0 = K₁.π.f 0 ≫ k.app X :=
    ψ.hom_f_zero_comp_π_f_zero.trans
      (congrArg (K₁.π.f 0 ≫ ·) (ChainComplex.single₀_map_f_zero (k.app X)))
  have hδ : b₁.inv ≫ (L'.leftDerived n).map (k.app X) = δ ≫ b₂.inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality (k.app X)
      K₁ K₂ ψ.hom hψ L' n
  have hδ' : HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex k' (.down ℕ)).app J.complex) n = δ := rfl
  let m₁ := homologyComparisonIso J.complex n (J.isoLeftDerivedObj L n) (η₁)
  let m₂ := homologyComparisonIso J.complex n (J.isoLeftDerivedObj L n) (η₂)
  have hn : e.app ((L.leftDerived n).obj X) ≫ m₂.hom = m₁.hom ≫ δ :=
    (homologyComparisonIso_naturality J.complex n
      (J.isoLeftDerivedObj L n) (η₂) (η₁) e k' h).trans (congrArg (m₁.hom ≫ ·) hδ')
  rw [projectionIsoObj_comp p₁ q₁, projectionIsoObj_comp p₂ q₂]
  change (m₁.hom ≫ b₁.inv) ≫ _ = e.app ((L.leftDerived n).obj X) ≫ (m₂.hom ≫ b₂.inv)
  rw [Category.assoc, hδ, ← Category.assoc m₁.hom, ← hn, Category.assoc]

end Squares

section TensorComposition

variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category C₀] [Abelian C₀] [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [Category D₀] [Abelian D₀] [Category D₁] [Abelian D₁] [Category D₂] [Abelian D₂]
  [EnoughProjectives C₀] [EnoughProjectives C₁] [EnoughProjectives C₂]
  {L₀ : C₀ ⥤ D₀} {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂}
  {A : D₀ ⥤ D₁} {B : D₁ ⥤ D₂} {T : D₀ ⥤ D₂}
  {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₂} {S : C₀ ⥤ C₂}
  [L₀.Additive] [L₁.Additive] [L₂.Additive]
  [A.Additive] [B.Additive] [T.Additive] [F.Additive] [G.Additive] [S.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [T.PreservesHomology]
  [F.PreservesHomology] [G.PreservesHomology] [S.PreservesHomology]
  [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects] [S.PreservesProjectiveObjects]
  (p : L₀ ⋙ A ≅ F ⋙ L₁) (q : L₁ ⋙ B ≅ G ⋙ L₂) (r : L₀ ⋙ T ≅ S ⋙ L₂)
  (e : A ⋙ B ⟶ T) (k : F ⋙ G ⟶ S)

local notation "η" => Iso.symm (Functor.associator L₀ A B) ≪≫
  Functor.isoWhiskerRight p B ≪≫ Functor.associator F L₁ B ≪≫ Functor.isoWhiskerLeft F q

attribute [local instance] preservesHomology_comp

set_option backward.isDefEq.respectTransparency false in
/-- If two successive comparisons agree with a single comparison through
natural transformations of the comparison functors, the agreement is retained on homology. -/
theorem projectionIsoObj_comp_naturality
    (h : ∀ X, e.app (L₀.obj X) ≫ r.hom.app X = (η).hom.app X ≫ L₂.map (k.app X))
    {X : C₀} (J : ProjectiveResolution X) (n : ℕ) :
    (B.map (projectionIsoObj L₀ A F p n J).hom ≫
        (projectionIsoObj L₁ B G q n (F.mapProjectiveResolution J)).hom) ≫
      (L₂.leftDerived n).map (k.app X) =
    e.app ((L₀.leftDerived n).obj X) ≫ (projectionIsoObj L₀ T S r n J).hom := by
  let K₁ := G.mapProjectiveResolution (F.mapProjectiveResolution J)
  let K₂ := S.mapProjectiveResolution J
  let ψ : K₁.complex ⟶ K₂.complex :=
    (NatTrans.mapHomologicalComplex k (.down ℕ)).app J.complex
  have hψ : ψ.f 0 ≫ K₂.π.f 0 = K₁.π.f 0 ≫ k.app X := by
    have h₁ : K₁.π.f 0 = G.map (F.map (J.π.f 0)) :=
      (mapProjectiveResolution_augmentation_zero G (F.mapProjectiveResolution J)).trans
        (congrArg G.map (mapProjectiveResolution_augmentation_zero F J))
    rw [h₁, mapProjectiveResolution_augmentation_zero S J]
    exact (k.naturality (J.π.f 0)).symm
  let k' := Functor.whiskerRight k L₂
  let δ := HomologicalComplex.homologyMap
    ((L₂.mapHomologicalComplex (.down ℕ)).map ψ) n
  let b₁ := K₁.isoLeftDerivedObj L₂ n
  let b₂ := K₂.isoLeftDerivedObj L₂ n
  have hδ : b₁.inv ≫ (L₂.leftDerived n).map (k.app X) = δ ≫ b₂.inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality (k.app X)
      K₁ K₂ ψ hψ L₂ n
  have hδ' : HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex k' (.down ℕ)).app J.complex) n = δ := rfl
  let m₁ := homologyComparisonIso J.complex n (J.isoLeftDerivedObj L₀ n) (η)
  let m₂ := homologyComparisonIso J.complex n (J.isoLeftDerivedObj L₀ n) r
  have hn : e.app ((L₀.leftDerived n).obj X) ≫ m₂.hom = m₁.hom ≫ δ :=
    (homologyComparisonIso_naturality J.complex n
      (J.isoLeftDerivedObj L₀ n) r (η) e k' h).trans (congrArg (m₁.hom ≫ ·) hδ')
  rw [projectionIsoObj_comp p q, projectionIsoObj_hom_factor r J n]
  change (m₁.hom ≫ b₁.inv) ≫ _ = e.app ((L₀.leftDerived n).obj X) ≫ (m₂.hom ≫ b₂.inv)
  rw [Category.assoc, hδ, ← Category.assoc m₁.hom, ← hn, Category.assoc]

end TensorComposition

section Comparison

variable {C D C' D' : Type*}
  [Category C] [Abelian C] [Category D] [Abelian D]
  [Category C'] [Abelian C'] [Category D'] [Abelian D']
  [EnoughProjectives C] [EnoughProjectives C']
  {L : C ⥤ D} {L' : C' ⥤ D'}
  {A B : D ⥤ D'} {F G : C ⥤ C'}
  [L.Additive] [L'.Additive] [A.Additive] [B.Additive] [F.Additive] [G.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [F.PreservesHomology] [G.PreservesHomology]
  [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
  (p : L ⋙ A ≅ F ⋙ L') (q : L ⋙ B ≅ G ⋙ L')
  (e : A ⟶ B) (k : F ⟶ G)

set_option backward.isDefEq.respectTransparency false in
/-- A natural map of ordinary projection comparisons gives a natural map of
derived projection comparisons, computed on a fixed resolution. -/
theorem projectionIsoObj_natural_comparison
    (h : ∀ X, e.app (L.obj X) ≫ q.hom.app X = p.hom.app X ≫ L'.map (k.app X))
    {X : C} (J : ProjectiveResolution X) (n : ℕ) :
    e.app ((L.leftDerived n).obj X) ≫ (projectionIsoObj L B G q n J).hom =
      (projectionIsoObj L A F p n J).hom ≫ (L'.leftDerived n).map (k.app X) := by
  let J₁ := F.mapProjectiveResolution J
  let J₂ := G.mapProjectiveResolution J
  let ψ := mapProjectiveResolutionHom J k
  let k' := Functor.whiskerRight k L'
  let δ := HomologicalComplex.homologyMap
    ((L'.mapHomologicalComplex (.down ℕ)).map ψ.hom) n
  let m₁ := homologyComparisonIso J.complex n (J.isoLeftDerivedObj L n) p
  let m₂ := homologyComparisonIso J.complex n (J.isoLeftDerivedObj L n) q
  let b₁ := J₁.isoLeftDerivedObj L' n
  let b₂ := J₂.isoLeftDerivedObj L' n
  have hψ : ψ.hom.f 0 ≫ J₂.π.f 0 = J₁.π.f 0 ≫ k.app X :=
    ψ.hom_f_zero_comp_π_f_zero.trans
      (congrArg (J₁.π.f 0 ≫ ·) (ChainComplex.single₀_map_f_zero (k.app X)))
  have hδ : b₁.inv ≫ (L'.leftDerived n).map (k.app X) = δ ≫ b₂.inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality (k.app X)
      J₁ J₂ ψ.hom hψ L' n
  have hδ' : HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex k' (.down ℕ)).app J.complex) n = δ := rfl
  have hn : e.app ((L.leftDerived n).obj X) ≫ m₂.hom = m₁.hom ≫ δ :=
    (homologyComparisonIso_naturality J.complex n
      (J.isoLeftDerivedObj L n) q p e k' h).trans (congrArg (m₁.hom ≫ ·) hδ')
  rw [projectionIsoObj_hom_factor p J n, projectionIsoObj_hom_factor q J n]
  change e.app ((L.leftDerived n).obj X) ≫ (m₂.hom ≫ b₂.inv) = (m₁.hom ≫ b₁.inv) ≫ _
  rw [← Category.assoc, hn, Category.assoc, Category.assoc, hδ]

end Comparison

end ClassicalFPP.LeftDerived
