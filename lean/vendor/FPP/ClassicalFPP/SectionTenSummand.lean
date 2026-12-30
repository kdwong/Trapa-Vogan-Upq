import ClassicalFPP.SectionTenAverage

/-! The invariant summand and injective objects. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace ClassicalFPP.SectionTen

variable {C D : Type*} [Category C] [Category D] [Abelian D]
  (F : C ⥤ D) (a : 𝟭 D ⟶ 𝟭 D)

/-- A natural idempotent whose fixed objects are the essential image of
F exhibits its image at X as a summand isomorphic to an object F(Y). -/
theorem summand (ha : ∀ X, a.app X ≫ a.app X = a.app X)
    (h : ∀ X, a.app X = 𝟙 X → F.essImage X) (X : D) :
    ∃ (Y : C) (i : F.obj Y ⟶ X) (p : X ⟶ F.obj Y), i ≫ p = 𝟙 _ ∧ p ≫ i = a.app X := by
  let u : X ⟶ X := a.app X
  let i := image.ι u
  let p := factorThruImage u
  have hp : p ≫ i = u := image.fac u
  have hu : i ≫ u = i := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hp]
    exact ha X
  have hi : i ≫ p = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hp, hu, Category.id_comp]
  have he : a.app (image u) = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.id_comp]
    exact (a.naturality i).symm.trans hu
  obtain ⟨Y,⟨e⟩⟩ := h _ he
  refine ⟨Y,e.hom ≫ i,p ≫ e.inv,?_,?_⟩
  · rw [Category.assoc, ← Category.assoc i, hi, Category.id_comp, e.hom_inv_id]
  · rw [Category.assoc, e.inv_hom_id_assoc]
    exact hp

/-- Extend a map into an inflated injective on the invariant summand,
then precompose with the canonical projection. -/
theorem injective_summand (ff : F.FullyFaithful) (ha : ∀ X, a.app X ≫ a.app X = a.app X)
    (h : ∀ X, a.app X = 𝟙 X ↔ F.essImage X) (I : C) [Injective I] :
    Injective (F.obj I) := by
  have := ff.faithful
  have := ff.full
  constructor
  intro X Y k f hf
  obtain ⟨U,i,p,hi,hp⟩ := summand F a ha (fun W ↦ (h W).mp) X
  obtain ⟨V,j,q,hj,hq⟩ := summand F a ha (fun W ↦ (h W).mp) Y
  have : Mono i := mono_of_mono_fac hi
  have he : (i ≫ f ≫ q) ≫ j = i ≫ f := by
    have hn : f ≫ a.app Y = a.app X ≫ f := a.naturality f
    rw [Category.assoc, Category.assoc, hq, hn, ← hp, Category.assoc p,
      ← Category.assoc i, hi, Category.id_comp]
  let m := F.preimage (i ≫ f ≫ q)
  have hm : F.map m = i ≫ f ≫ q := F.map_preimage _
  have : Mono m := F.mono_of_mono_map (by rw [hm]; exact mono_of_mono_fac he)
  let u := F.preimage (i ≫ k)
  let t := Injective.factorThru u m
  have ht : (i ≫ f ≫ q) ≫ F.map t = i ≫ k := by
    rw [← hm, ← F.map_comp, show m ≫ t = u from Injective.comp_factorThru u m]
    exact F.map_preimage _
  have hn : a.app X ≫ k = k := by
    have hI := (h (F.obj I)).mpr ⟨I,⟨Iso.refl _⟩⟩
    exact (a.naturality k).symm.trans (by change k ≫ a.app (F.obj I) = k; rw [hI, Category.comp_id])
  refine ⟨q ≫ F.map t, ?_⟩
  have hu : f ≫ q = p ≫ i ≫ f ≫ q := by
    have hq' : a.app Y ≫ q = q := by rw [← hq, Category.assoc, hj, Category.comp_id]
    have hfn : f ≫ a.app Y = a.app X ≫ f := a.naturality f
    rw [← Category.assoc p i, hp, ← Category.assoc, ← hfn, Category.assoc, hq']
  rw [← Category.assoc, hu, Category.assoc,
    ht, ← Category.assoc, hp, hn]

end ClassicalFPP.SectionTen
